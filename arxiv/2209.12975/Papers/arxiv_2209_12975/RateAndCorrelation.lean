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

public import Papers.arxiv_2209_12975.ExactOutage
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Rate, Power, and Time-Correlation Properties and Series Truncation Analysis for HARQ-IR

This module formalizes Section IV-B (discussions on the decoupled asymptotic outage probability
with respect to transmit powers, transmission rate, and channel time correlation) and Section V
(finite multi-index series truncation, exponential truncation error bounds, convergence of the
truncated outage probability, and concrete benchmark evaluations) of the source paper.

In the high-SNR regime, the asymptotic outage probability
`p_{out_asy, K} = 𝒢_K(2 ^ R) * (ℓ(ρ, K))⁻¹ * (P_Π * ∏ k, σ_k²)⁻¹` decouples the impacts of:

1. **Transmit power** via the product `P_Π = ∏ k, P_k`: `p_{out_asy, K}` depends on the transmit
   power vector `P` solely through `P_Π` and is strictly decreasing in `P_Π`.
2. **Target transmission rate** `R` via the rate factor `𝒢_K(2 ^ R)`: for `K ≥ 1`, its first and
   second derivatives with respect to `R` are closed-form nonnegative (and strictly positive for
   `R > 0`) expressions, establishing that `R ↦ 𝒢_K(2 ^ R)` is strictly increasing and strictly
   convex on `[0, ∞)`, and decreases with the round count `K` on `0 ≤ R * ln 2 ≤ K`.
3. **Channel time correlation** `ρ` via the correlation loss factor `ℓ(ρ, K)`: at zero correlation
   `ℓ(0, K) = 1`, while for all `|ρ| < 1` and `δ ≥ 1` one has `0 < ℓ(ρ, K) ≤ 1`, proving that time
   correlation increases the asymptotic outage probability relative to independent Rayleigh fading.
4. **Finite series truncation** of order `N` (`∑ k, l_k ≤ N`) for the exact outage probability
   `p_{out, K}`: using the homogeneous-degree multinomial identity for the negative-multinomial
   weights `W_l`, the truncation remainder satisfies the exact geometric identity
   `1 - ∑_{∑ l_k ≤ N} W_l = (∑ k, w_k)^{N + 1}`, yielding an explicit exponential truncation error
   bound `(∑ k, w_k)^{N + 1}` and convergence of the truncated outage probability as `N → ∞`.

## Main declarations

* `Papers.arxiv_2209_12975.harqAsymptoticOutageProb_congr_powerProduct`,
  `Papers.arxiv_2209_12975.harqAsymptoticOutageProb_antitone_powerProduct`,
  `Papers.arxiv_2209_12975.harqAsymptoticOutageProb_strictAnti_powerProduct`: dependence of the
  asymptotic outage probability on `P` solely through `P_Π = ∏ k, P_k` and its anti-monotonicity.
* `Papers.arxiv_2209_12975.harqRateFactor`,
  `Papers.arxiv_2209_12975.harqRateFactorFirstDeriv`,
  `Papers.arxiv_2209_12975.harqRateFactorSecondDeriv`: the rate factor `𝒢_K(2 ^ R)` and its
  closed-form first and second derivatives with respect to `R`.
* `Papers.arxiv_2209_12975.hasDerivAt_harqRateFactor`,
  `Papers.arxiv_2209_12975.deriv_harqRateFactor`,
  `Papers.arxiv_2209_12975.harqRateFactorFirstDeriv_nonneg`,
  `Papers.arxiv_2209_12975.harqRateFactorFirstDeriv_pos`: first derivative identity and positivity
  for `R ↦ 𝒢_K(2 ^ R)`.
* `Papers.arxiv_2209_12975.hasDerivAt_harqRateFactorFirstDeriv`,
  `Papers.arxiv_2209_12975.deriv_deriv_harqRateFactor`,
  `Papers.arxiv_2209_12975.harqRateFactorSecondDeriv_nonneg`,
  `Papers.arxiv_2209_12975.harqRateFactorSecondDeriv_pos`: second derivative identity and
  positivity for `R ↦ 𝒢_K(2 ^ R)`.
* `Papers.arxiv_2209_12975.monotoneOn_harqRateFactor`,
  `Papers.arxiv_2209_12975.strictMonoOn_harqRateFactor`,
  `Papers.arxiv_2209_12975.convexOn_harqRateFactor`,
  `Papers.arxiv_2209_12975.strictConvexOn_harqRateFactor`,
  `Papers.arxiv_2209_12975.harqRateFactor_succ_le`: strict monotonicity, convexity on `[0, ∞)`,
  and round-monotonicity in `K` of `𝒢_K(2 ^ R)`.
* `Papers.arxiv_2209_12975.harqCorrLossFactor_zero_corr`,
  `Papers.arxiv_2209_12975.harqCorrLossFactor_le_one`,
  `Papers.arxiv_2209_12975.harqAsymptoticOutageProb_zero_corr_le`: zero-correlation evaluation
  `ℓ(0, K) = 1`, upper bound `ℓ(ρ, K) ≤ 1`, and degradation of asymptotic outage probability under
  time correlation.
* `Papers.arxiv_2209_12975.harqTruncationFinset`,
  `Papers.arxiv_2209_12975.harqHomogeneousFinset`,
  `Papers.arxiv_2209_12975.harqTruncatedOutageProb`: finite multi-index truncation sets
  `{l | ∑ k, l_k ≤ N}` and `{l | ∑ k, l_k = t}` and the order-`N` truncated outage probability.
* `Papers.arxiv_2209_12975.sum_harqHomogeneousFinset_harqWeight`,
  `Papers.arxiv_2209_12975.one_sub_sum_harqTruncationFinset_harqWeight`,
  `Papers.arxiv_2209_12975.harqOutageProb_sub_harqTruncatedOutageProb_le_pow`,
  `Papers.arxiv_2209_12975.tendsto_harqTruncatedOutageProb_atTop`: exact multinomial homogeneous
  weight sum, closed-form geometric truncation tail `(∑ k, w_k)^{N + 1}`, exponential truncation
  error bound, and convergence of the truncated outage probability to `harqOutageProb` as `N → ∞`.
* `Papers.arxiv_2209_12975.harqBenchmarkFourRound_asymptoticOutageProb_pos`,
  `Papers.arxiv_2209_12975.harqRateFactor_four_two`: concrete Section V benchmark instantiation
  for `K = 4`, `σ_k = 1`, `P_k = 10`, `ρ = 1 / 2`, `δ = 1`, `R = 2`, `N = 3`.

## Source correspondence

* `\label{sec:asy}`, `\label{eqn:out_pro_hat_G_asy_def}`: Section IV-B
  discussions on transmission power, transmission rate, and channel time correlation.
* `\label{eqn:g_K_fir_der}`: `Papers.arxiv_2209_12975.harqRateFactorFirstDeriv`,
  `Papers.arxiv_2209_12975.hasDerivAt_harqRateFactor`,
  `Papers.arxiv_2209_12975.deriv_harqRateFactor`,
  `Papers.arxiv_2209_12975.harqRateFactorFirstDeriv_nonneg`,
  `Papers.arxiv_2209_12975.harqRateFactorFirstDeriv_pos`.
* `\label{eqn:g_K_fun_sec_der}`: `Papers.arxiv_2209_12975.harqRateFactorSecondDeriv`,
  `Papers.arxiv_2209_12975.hasDerivAt_harqRateFactorFirstDeriv`,
  `Papers.arxiv_2209_12975.deriv_deriv_harqRateFactor`,
  `Papers.arxiv_2209_12975.harqRateFactorSecondDeriv_nonneg`,
  `Papers.arxiv_2209_12975.harqRateFactorSecondDeriv_pos`,
  `Papers.arxiv_2209_12975.monotoneOn_harqRateFactor`,
  `Papers.arxiv_2209_12975.strictMonoOn_harqRateFactor`,
  `Papers.arxiv_2209_12975.convexOn_harqRateFactor`,
  `Papers.arxiv_2209_12975.strictConvexOn_harqRateFactor`.
* `\label{fig:coding}`: `Papers.arxiv_2209_12975.harqRateFactor_succ_le`.
* `\label{eqn:ell_def}`, `\label{fig:corr}`:
  `Papers.arxiv_2209_12975.harqCorrLossFactor_zero_corr`,
  `Papers.arxiv_2209_12975.harqCorrLossFactor_le_one`,
  `Papers.arxiv_2209_12975.harqAsymptoticOutageProb_zero_corr_le`.
* `\label{sec:num_res}`, `\label{fig:div}`:
  `Papers.arxiv_2209_12975.harqTruncationFinset`,
  `Papers.arxiv_2209_12975.harqTruncatedOutageProb`,
  `Papers.arxiv_2209_12975.harqOutageProb_sub_harqTruncatedOutageProb_le_pow`,
  `Papers.arxiv_2209_12975.tendsto_harqTruncatedOutageProb_atTop`,
  `Papers.arxiv_2209_12975.harqBenchmarkFourRound_asymptoticOutageProb_pos`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2209_12975

/-! ### Section IV-B.1: Impact of Transmission Power -/

/-- The asymptotic outage probability `harqAsymptoticOutageProb P σ ρ δ R` depends on the transmit
power vector `P` solely through the power product `harqPowerProduct P = ∏ k, P_k`. -/
theorem harqAsymptoticOutageProb_congr_powerProduct {K : ℕ} {P₁ P₂ : Fin K → ℝ}
    (hP : harqPowerProduct P₁ = harqPowerProduct P₂) (σ : Fin K → ℝ) (ρ : ℝ) (δ : ℕ) (R : ℝ) :
    harqAsymptoticOutageProb P₁ σ ρ δ R = harqAsymptoticOutageProb P₂ σ ρ δ R := by
  rw [harqAsymptoticOutageProb_def, harqAsymptoticOutageProb_def, hP]

/-- Increasing the transmit power product `harqPowerProduct P` decreases the asymptotic outage
probability whenever the rate factor is nonnegative and the channel parameters are valid. -/
theorem harqAsymptoticOutageProb_antitone_powerProduct {K : ℕ} {P₁ P₂ σ : Fin K → ℝ} {ρ : ℝ}
    {δ : ℕ} {R : ℝ} (hR : 0 ≤ harqRatePolynomial K ((2 : ℝ) ^ R)) (hσ : ∀ k, σ k ≠ 0)
    (hρ : |ρ| < 1) (hδ : 1 ≤ δ) (hP₁ : 0 < harqPowerProduct P₁)
    (hP : harqPowerProduct P₁ ≤ harqPowerProduct P₂) :
    harqAsymptoticOutageProb P₂ σ ρ δ R ≤ harqAsymptoticOutageProb P₁ σ ρ δ R := by
  rw [harqAsymptoticOutageProb_def, harqAsymptoticOutageProb_def]
  have hℓ : 0 < harqCorrLossFactor K ρ δ := harqCorrLossFactor_pos K hρ hδ
  have hσ_prod : 0 < ∏ k : Fin K, (σ k) ^ 2 :=
    Finset.prod_pos fun k _ ↦ sq_pos_of_ne_zero (hσ k)
  have hinv :
      (harqPowerProduct P₂ * ∏ k : Fin K, (σ k) ^ 2)⁻¹ ≤
        (harqPowerProduct P₁ * ∏ k : Fin K, (σ k) ^ 2)⁻¹ :=
    inv_anti₀ (mul_pos hP₁ hσ_prod) (mul_le_mul_of_nonneg_right hP hσ_prod.le)
  exact mul_le_mul_of_nonneg_left hinv (mul_nonneg hR (inv_nonneg.mpr hℓ.le))

/-- Strictly increasing the transmit power product `harqPowerProduct P` strictly decreases the
asymptotic outage probability whenever the rate factor is positive and the channel parameters are
valid. -/
theorem harqAsymptoticOutageProb_strictAnti_powerProduct {K : ℕ} {P₁ P₂ σ : Fin K → ℝ} {ρ : ℝ}
    {δ : ℕ} {R : ℝ} (hR : 0 < harqRatePolynomial K ((2 : ℝ) ^ R)) (hσ : ∀ k, σ k ≠ 0)
    (hρ : |ρ| < 1) (hδ : 1 ≤ δ) (hP₁ : 0 < harqPowerProduct P₁)
    (hP : harqPowerProduct P₁ < harqPowerProduct P₂) :
    harqAsymptoticOutageProb P₂ σ ρ δ R < harqAsymptoticOutageProb P₁ σ ρ δ R := by
  rw [harqAsymptoticOutageProb_def, harqAsymptoticOutageProb_def]
  have hℓ : 0 < harqCorrLossFactor K ρ δ := harqCorrLossFactor_pos K hρ hδ
  have hσ_prod : 0 < ∏ k : Fin K, (σ k) ^ 2 :=
    Finset.prod_pos fun k _ ↦ sq_pos_of_ne_zero (hσ k)
  have hinv :
      (harqPowerProduct P₂ * ∏ k : Fin K, (σ k) ^ 2)⁻¹ <
        (harqPowerProduct P₁ * ∏ k : Fin K, (σ k) ^ 2)⁻¹ :=
    inv_strictAnti₀ (mul_pos hP₁ hσ_prod) (mul_lt_mul_of_pos_right hP hσ_prod)
  exact mul_lt_mul_of_pos_left hinv (mul_pos hR (inv_pos.mpr hℓ))

/-! ### Section IV-B.2: Effect of Transmission Rate -/

/-- The rate factor `𝒢_K(2 ^ R)` viewed as a function of the target transmission rate `R : ℝ`. -/
def harqRateFactor (K : ℕ) (R : ℝ) : ℝ :=
  harqRatePolynomial K ((2 : ℝ) ^ R)

/-- Unfolds `harqRateFactor`. -/
theorem harqRateFactor_def (K : ℕ) (R : ℝ) :
    harqRateFactor K R = harqRatePolynomial K ((2 : ℝ) ^ R) := by
  rfl

/-- Explicit expansion of `harqRateFactor K R` using `ln (2 ^ R) = R ln 2` and reversing the
summation index `j = K - 1 - k`. -/
theorem harqRateFactor_eq_sum_range (K : ℕ) (R : ℝ) :
    harqRateFactor K R =
      (-1 : ℝ) ^ K +
        (2 : ℝ) ^ R * ∑ j ∈ Finset.range K,
          (-1 : ℝ) ^ (K - 1 - j) * (R * Real.log 2) ^ j / (j.factorial : ℝ) := by
  rw [harqRateFactor_def, harqRatePolynomial_def, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  congr 2
  rw [← Finset.sum_range_reflect
    (fun j ↦ (-1 : ℝ) ^ (K - 1 - j) * (R * Real.log 2) ^ j / (j.factorial : ℝ)) K]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have hsub : K - 1 - (K - 1 - k) = k := by omega
  rw [hsub]

/-- For `K = m + 1`, `harqRateFactor (m + 1) R` factors out `(-1) ^ m` from the truncated
exponential series of `-R ln 2`. -/
theorem harqRateFactor_succ_eq (m : ℕ) (R : ℝ) :
    harqRateFactor (m + 1) R =
      (-1 : ℝ) ^ (m + 1) +
        (-1 : ℝ) ^ m * (2 : ℝ) ^ R * ∑ j ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ j * (R * Real.log 2) ^ j / (j.factorial : ℝ) := by
  rw [harqRateFactor_eq_sum_range (m + 1) R, Nat.add_sub_cancel]
  have hsum :
      (∑ j ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ (m - j) * (R * Real.log 2) ^ j / (j.factorial : ℝ)) =
      (-1 : ℝ) ^ m * ∑ j ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ j * (R * Real.log 2) ^ j / (j.factorial : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hsign : (-1 : ℝ) ^ (m - j) = (-1 : ℝ) ^ m * (-1 : ℝ) ^ j := by
      have h1 : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by
        rw [← mul_pow]
        norm_num
      have h2 : m - j + j = m := by omega
      calc (-1 : ℝ) ^ (m - j)
          = (-1 : ℝ) ^ (m - j) * ((-1 : ℝ) ^ j * (-1 : ℝ) ^ j) := by rw [h1, mul_one]
        _ = ((-1 : ℝ) ^ (m - j) * (-1 : ℝ) ^ j) * (-1 : ℝ) ^ j := by ring
        _ = (-1 : ℝ) ^ m * (-1 : ℝ) ^ j := by rw [← pow_add, h2]
    rw [hsign]
    ring
  rw [hsum]
  ring

/-- For a single round `K = 1`, `harqRateFactor 1 R = 2 ^ R - 1`. -/
theorem harqRateFactor_one (R : ℝ) :
    harqRateFactor 1 R = (2 : ℝ) ^ R - 1 := by
  rw [harqRateFactor_succ_eq 0 R]
  simp
  ring

/-- At zero transmission rate `R = 0`, `harqRateFactor (m + 1) 0 = 0` for all `m : ℕ`. -/
@[simp]
theorem harqRateFactor_zero (m : ℕ) :
    harqRateFactor (m + 1) 0 = 0 := by
  rw [harqRateFactor_succ_eq m 0]
  have hsum : (∑ j ∈ Finset.range (m + 1),
      (-1 : ℝ) ^ j * (0 * Real.log 2) ^ j / (j.factorial : ℝ)) = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj0
      rw [zero_mul, zero_pow hj0, mul_zero, zero_div]
    · intro h
      exact (h (Finset.mem_range.mpr (Nat.zero_lt_succ m))).elim
  rw [hsum, Real.rpow_zero, pow_succ]
  ring

/-- Alternating recurrence relation connecting `harqRateFactor (m + 2) R` and
`harqRateFactor (m + 1) R`. -/
theorem harqRateFactor_succ_succ (m : ℕ) (R : ℝ) :
    harqRateFactor (m + 2) R =
      (2 : ℝ) ^ R * (R * Real.log 2) ^ (m + 1) / ((m + 1).factorial : ℝ) -
        harqRateFactor (m + 1) R := by
  rw [harqRateFactor_succ_eq (m + 1) R, harqRateFactor_succ_eq m R,
    Finset.sum_range_succ]
  have hsq : (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (m + 1) = 1 := by
    rw [← mul_pow]
    norm_num
  have hpow1 : (-1 : ℝ) ^ (m + 1 + 1) = -(-1 : ℝ) ^ (m + 1) := by
    rw [pow_succ]
    ring
  have hpow2 : (-1 : ℝ) ^ (m + 1) = -(-1 : ℝ) ^ m := by
    rw [pow_succ]
    ring
  calc (-1 : ℝ) ^ (m + 1 + 1) +
        (-1 : ℝ) ^ (m + 1) * (2 : ℝ) ^ R *
          ((∑ x ∈ Finset.range (m + 1),
              (-1 : ℝ) ^ x * (R * Real.log 2) ^ x / (x.factorial : ℝ)) +
            (-1 : ℝ) ^ (m + 1) * (R * Real.log 2) ^ (m + 1) / ((m + 1).factorial : ℝ))
      = ((-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (m + 1)) *
          ((2 : ℝ) ^ R * (R * Real.log 2) ^ (m + 1) / ((m + 1).factorial : ℝ)) +
          (-1 : ℝ) ^ (m + 1 + 1) +
          (-1 : ℝ) ^ (m + 1) * (2 : ℝ) ^ R *
            ∑ x ∈ Finset.range (m + 1),
              (-1 : ℝ) ^ x * (R * Real.log 2) ^ x / (x.factorial : ℝ) := by
        ring
    _ = (2 : ℝ) ^ R * (R * Real.log 2) ^ (m + 1) / ((m + 1).factorial : ℝ) -
          ((-1 : ℝ) ^ (m + 1) +
            (-1 : ℝ) ^ m * (2 : ℝ) ^ R *
              ∑ x ∈ Finset.range (m + 1),
                (-1 : ℝ) ^ x * (R * Real.log 2) ^ x / (x.factorial : ℝ)) := by
        rw [hsq, one_mul, hpow1]
        nth_rw 2 [hpow2]
        ring

/-- The closed-form first derivative `d 𝒢_K(2 ^ R) / dR = ln 2 * (R ln 2)^{K - 1} / (K - 1)! * 2^R`
of the rate factor with respect to the transmission rate `R`. -/
def harqRateFactorFirstDeriv (K : ℕ) (R : ℝ) : ℝ :=
  Real.log 2 * (R * Real.log 2) ^ (K - 1) / ((K - 1).factorial : ℝ) * (2 : ℝ) ^ R

/-- Unfolds `harqRateFactorFirstDeriv`. -/
theorem harqRateFactorFirstDeriv_def (K : ℕ) (R : ℝ) :
    harqRateFactorFirstDeriv K R =
      Real.log 2 * (R * Real.log 2) ^ (K - 1) / ((K - 1).factorial : ℝ) * (2 : ℝ) ^ R := by
  rfl

/-- The closed-form second derivative
`d² 𝒢_K(2 ^ R) / dR² = (ln 2)² / (K - 1)! * (2^R (R ln 2)^{K - 1} + (K - 1) 2^R (R ln 2)^{K - 2})`
of the rate factor with respect to the transmission rate `R`. -/
def harqRateFactorSecondDeriv (K : ℕ) (R : ℝ) : ℝ :=
  (Real.log 2) ^ 2 / ((K - 1).factorial : ℝ) *
    ((2 : ℝ) ^ R * (R * Real.log 2) ^ (K - 1) +
      ((K - 1 : ℕ) : ℝ) * (2 : ℝ) ^ R * (R * Real.log 2) ^ (K - 2))

/-- Unfolds `harqRateFactorSecondDeriv`. -/
theorem harqRateFactorSecondDeriv_def (K : ℕ) (R : ℝ) :
    harqRateFactorSecondDeriv K R =
      (Real.log 2) ^ 2 / ((K - 1).factorial : ℝ) *
        ((2 : ℝ) ^ R * (R * Real.log 2) ^ (K - 1) +
          ((K - 1 : ℕ) : ℝ) * (2 : ℝ) ^ R * (R * Real.log 2) ^ (K - 2)) := by
  rfl

private theorem hasDerivAt_two_rpow (R : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (2 : ℝ) ^ x) ((2 : ℝ) ^ R * Real.log 2) R := by
  simpa [mul_comm] using (hasDerivAt_id R).const_rpow (by norm_num : (0 : ℝ) < 2)

private theorem hasDerivAt_mul_log_two_pow (n : ℕ) (R : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (x * Real.log 2) ^ (n + 1))
      (((n + 1 : ℕ) : ℝ) * (R * Real.log 2) ^ n * Real.log 2) R := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x * Real.log 2) (Real.log 2) R := by
    simpa using (hasDerivAt_id R).mul_const (Real.log 2)
  have h2 := h1.pow (n + 1)
  change HasDerivAt (fun x : ℝ ↦ (x * Real.log 2) ^ (n + 1))
    (((n + 1 : ℕ) : ℝ) * (R * Real.log 2) ^ (n + 1 - 1) * Real.log 2) R at h2
  simpa [Nat.add_sub_cancel] using h2

/-- For all `K = m + 1 ≥ 1` and `R : ℝ`, `harqRateFactor (m + 1)` has derivative
`harqRateFactorFirstDeriv (m + 1) R` at `R`. -/
theorem hasDerivAt_harqRateFactor (m : ℕ) (R : ℝ) :
    HasDerivAt (harqRateFactor (m + 1)) (harqRateFactorFirstDeriv (m + 1) R) R := by
  induction m generalizing R with
  | zero =>
    have hfun : harqRateFactor 1 = fun x : ℝ ↦ (2 : ℝ) ^ x - 1 := funext harqRateFactor_one
    rw [hfun, harqRateFactorFirstDeriv_def]
    simpa [mul_comm] using (hasDerivAt_two_rpow R).sub_const 1
  | succ m ih =>
    have hfun : harqRateFactor (m + 2) =
        fun x : ℝ ↦
          (2 : ℝ) ^ x * (x * Real.log 2) ^ (m + 1) / ((m + 1).factorial : ℝ) -
            harqRateFactor (m + 1) x :=
      funext (harqRateFactor_succ_succ m)
    rw [hfun]
    have hprod :
        HasDerivAt (fun x : ℝ ↦ (2 : ℝ) ^ x * (x * Real.log 2) ^ (m + 1))
          ((2 : ℝ) ^ R * Real.log 2 * (R * Real.log 2) ^ (m + 1) +
            (2 : ℝ) ^ R * (((m + 1 : ℕ) : ℝ) * (R * Real.log 2) ^ m * Real.log 2)) R :=
      (hasDerivAt_two_rpow R).mul (hasDerivAt_mul_log_two_pow m R)
    have hterm :
        HasDerivAt
          (fun x : ℝ ↦
            (2 : ℝ) ^ x * (x * Real.log 2) ^ (m + 1) / ((m + 1).factorial : ℝ) -
              harqRateFactor (m + 1) x)
          (((2 : ℝ) ^ R * Real.log 2 * (R * Real.log 2) ^ (m + 1) +
              (2 : ℝ) ^ R * (((m + 1 : ℕ) : ℝ) * (R * Real.log 2) ^ m * Real.log 2)) /
            ((m + 1).factorial : ℝ) - harqRateFactorFirstDeriv (m + 1) R) R :=
      (hprod.div_const ((m + 1).factorial : ℝ)).sub (ih R)
    refine hterm.congr_deriv ?_
    rw [harqRateFactorFirstDeriv_def (m + 1) R, harqRateFactorFirstDeriv_def (m + 2) R]
    have hsub1 : m + 1 - 1 = m := rfl
    have hsub2 : m + 2 - 1 = m + 1 := rfl
    rw [hsub1, hsub2]
    have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hmfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [hfac]
    field_simp [hm1_ne, hmfac_ne]
    ring

/-- The derivative of `harqRateFactor (m + 1)` at `R` equals
`harqRateFactorFirstDeriv (m + 1) R`. -/
@[simp]
theorem deriv_harqRateFactor (m : ℕ) (R : ℝ) :
    deriv (harqRateFactor (m + 1)) R = harqRateFactorFirstDeriv (m + 1) R :=
  (hasDerivAt_harqRateFactor m R).deriv

/-- For `0 ≤ R`, the first derivative `harqRateFactorFirstDeriv K R` is nonnegative. -/
theorem harqRateFactorFirstDeriv_nonneg {K : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ harqRateFactorFirstDeriv K R := by
  rw [harqRateFactorFirstDeriv_def]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2R : 0 < (2 : ℝ) ^ R := Real.rpow_pos_of_pos (by norm_num) R
  positivity

/-- For `0 < R`, the first derivative `harqRateFactorFirstDeriv K R` is strictly positive. -/
theorem harqRateFactorFirstDeriv_pos {K : ℕ} {R : ℝ} (hR : 0 < R) :
    0 < harqRateFactorFirstDeriv K R := by
  rw [harqRateFactorFirstDeriv_def]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2R : 0 < (2 : ℝ) ^ R := Real.rpow_pos_of_pos (by norm_num) R
  have hfac : 0 < ((K - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  positivity

/-- For all `K = m + 1 ≥ 1` and `R : ℝ`, `harqRateFactorFirstDeriv (m + 1)` has derivative
`harqRateFactorSecondDeriv (m + 1) R` at `R`. -/
theorem hasDerivAt_harqRateFactorFirstDeriv (m : ℕ) (R : ℝ) :
    HasDerivAt (harqRateFactorFirstDeriv (m + 1)) (harqRateFactorSecondDeriv (m + 1) R) R := by
  cases m with
  | zero =>
    have hfun : harqRateFactorFirstDeriv 1 = fun x : ℝ ↦ Real.log 2 * (2 : ℝ) ^ x := by
      ext x
      simp [harqRateFactorFirstDeriv_def]
    rw [hfun, harqRateFactorSecondDeriv_def]
    simpa [sq, mul_assoc, mul_comm, mul_left_comm] using
      (hasDerivAt_two_rpow R).const_mul (Real.log 2)
  | succ n =>
    have hsub1 : n + 2 - 1 = n + 1 := rfl
    have hsub2 : n + 2 - 2 = n := rfl
    have hfun : harqRateFactorFirstDeriv (n + 2) =
        fun x : ℝ ↦
          Real.log 2 / ((n + 1).factorial : ℝ) *
            ((2 : ℝ) ^ x * (x * Real.log 2) ^ (n + 1)) := by
      ext x
      rw [harqRateFactorFirstDeriv_def, hsub1]
      ring
    rw [hfun]
    have hprod :
        HasDerivAt (fun x : ℝ ↦ (2 : ℝ) ^ x * (x * Real.log 2) ^ (n + 1))
          ((2 : ℝ) ^ R * Real.log 2 * (R * Real.log 2) ^ (n + 1) +
            (2 : ℝ) ^ R * (((n + 1 : ℕ) : ℝ) * (R * Real.log 2) ^ n * Real.log 2)) R :=
      (hasDerivAt_two_rpow R).mul (hasDerivAt_mul_log_two_pow n R)
    have hterm := hprod.const_mul (Real.log 2 / ((n + 1).factorial : ℝ))
    refine hterm.congr_deriv ?_
    rw [harqRateFactorSecondDeriv_def, hsub1, hsub2]
    ring

/-- The second derivative of `harqRateFactor (m + 1)` at `R` equals
`harqRateFactorSecondDeriv (m + 1) R`. -/
@[simp]
theorem deriv_deriv_harqRateFactor (m : ℕ) (R : ℝ) :
    deriv (deriv (harqRateFactor (m + 1))) R = harqRateFactorSecondDeriv (m + 1) R := by
  have hfun : deriv (harqRateFactor (m + 1)) = harqRateFactorFirstDeriv (m + 1) :=
    funext (deriv_harqRateFactor m)
  rw [hfun]
  exact (hasDerivAt_harqRateFactorFirstDeriv m R).deriv

/-- For `0 ≤ R`, the second derivative `harqRateFactorSecondDeriv K R` is nonnegative. -/
theorem harqRateFactorSecondDeriv_nonneg {K : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ harqRateFactorSecondDeriv K R := by
  rw [harqRateFactorSecondDeriv_def]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2R : 0 < (2 : ℝ) ^ R := Real.rpow_pos_of_pos (by norm_num) R
  positivity

/-- For `0 < R`, the second derivative `harqRateFactorSecondDeriv K R` is strictly positive. -/
theorem harqRateFactorSecondDeriv_pos {K : ℕ} {R : ℝ} (hR : 0 < R) :
    0 < harqRateFactorSecondDeriv K R := by
  rw [harqRateFactorSecondDeriv_def]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2R : 0 < (2 : ℝ) ^ R := Real.rpow_pos_of_pos (by norm_num) R
  have hfac : 0 < ((K - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h1 : 0 < (2 : ℝ) ^ R * (R * Real.log 2) ^ (K - 1) := by positivity
  have h2 : 0 ≤ ((K - 1 : ℕ) : ℝ) * (2 : ℝ) ^ R * (R * Real.log 2) ^ (K - 2) := by positivity
  exact mul_pos (div_pos (sq_pos_of_pos hlog2) hfac) (add_pos_of_pos_of_nonneg h1 h2)

/-- `harqRateFactor (m + 1)` is differentiable everywhere on `ℝ`. -/
theorem differentiable_harqRateFactor (m : ℕ) :
    Differentiable ℝ (harqRateFactor (m + 1)) :=
  fun R ↦ (hasDerivAt_harqRateFactor m R).differentiableAt

/-- `harqRateFactorFirstDeriv (m + 1)` is differentiable everywhere on `ℝ`. -/
theorem differentiable_harqRateFactorFirstDeriv (m : ℕ) :
    Differentiable ℝ (harqRateFactorFirstDeriv (m + 1)) :=
  fun R ↦ (hasDerivAt_harqRateFactorFirstDeriv m R).differentiableAt

/-- `harqRateFactor (m + 1)` is monotone nondecreasing on `[0, ∞)`. -/
theorem monotoneOn_harqRateFactor (m : ℕ) :
    MonotoneOn (harqRateFactor (m + 1)) (Ici 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (differentiable_harqRateFactor m).continuous.continuousOn
    (fun x _ ↦ (hasDerivAt_harqRateFactor m x).hasDerivWithinAt) ?_
  intro x hx
  rw [interior_Ici, mem_Ioi] at hx
  exact harqRateFactorFirstDeriv_nonneg hx.le

/-- `harqRateFactor (m + 1)` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_harqRateFactor (m : ℕ) :
    StrictMonoOn (harqRateFactor (m + 1)) (Ici 0) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
    (differentiable_harqRateFactor m).continuous.continuousOn
    (fun x _ ↦ (hasDerivAt_harqRateFactor m x).hasDerivWithinAt) ?_
  intro x hx
  rw [interior_Ici, mem_Ioi] at hx
  exact harqRateFactorFirstDeriv_pos hx

/-- For `1 ≤ K` and `0 ≤ R`, `harqRateFactor K R` is nonnegative. -/
theorem harqRateFactor_nonneg {K : ℕ} (hK : 1 ≤ K) {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ harqRateFactor K R := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hK
  rw [← harqRateFactor_zero m]
  exact monotoneOn_harqRateFactor m (le_rfl : (0 : ℝ) ∈ Ici 0) hR hR

/-- For `1 ≤ K` and `0 < R`, `harqRateFactor K R` is strictly positive. -/
theorem harqRateFactor_pos {K : ℕ} (hK : 1 ≤ K) {R : ℝ} (hR : 0 < R) :
    0 < harqRateFactor K R := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hK
  rw [← harqRateFactor_zero m]
  exact strictMonoOn_harqRateFactor m (le_rfl : (0 : ℝ) ∈ Ici 0) hR.le hR

/-- `harqRateFactorFirstDeriv (m + 1)` is monotone nondecreasing on `[0, ∞)`. -/
theorem monotoneOn_harqRateFactorFirstDeriv (m : ℕ) :
    MonotoneOn (harqRateFactorFirstDeriv (m + 1)) (Ici 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (differentiable_harqRateFactorFirstDeriv m).continuous.continuousOn
    (fun x _ ↦ (hasDerivAt_harqRateFactorFirstDeriv m x).hasDerivWithinAt) ?_
  intro x hx
  rw [interior_Ici, mem_Ioi] at hx
  exact harqRateFactorSecondDeriv_nonneg hx.le

/-- `harqRateFactorFirstDeriv (m + 1)` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_harqRateFactorFirstDeriv (m : ℕ) :
    StrictMonoOn (harqRateFactorFirstDeriv (m + 1)) (Ici 0) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
    (differentiable_harqRateFactorFirstDeriv m).continuous.continuousOn
    (fun x _ ↦ (hasDerivAt_harqRateFactorFirstDeriv m x).hasDerivWithinAt) ?_
  intro x hx
  rw [interior_Ici, mem_Ioi] at hx
  exact harqRateFactorSecondDeriv_pos hx

/-- `harqRateFactor (m + 1)` is convex on `[0, ∞)`. -/
theorem convexOn_harqRateFactor (m : ℕ) :
    ConvexOn ℝ (Ici 0) (harqRateFactor (m + 1)) := by
  have hmono : MonotoneOn (deriv (harqRateFactor (m + 1))) (interior (Ici 0)) := by
    rw [funext (deriv_harqRateFactor m)]
    exact (monotoneOn_harqRateFactorFirstDeriv m).mono interior_subset
  exact hmono.convexOn_of_deriv (convex_Ici 0)
    (differentiable_harqRateFactor m).continuous.continuousOn
    (differentiable_harqRateFactor m).differentiableOn

/-- `harqRateFactor (m + 1)` is strictly convex on `[0, ∞)`. -/
theorem strictConvexOn_harqRateFactor (m : ℕ) :
    StrictConvexOn ℝ (Ici 0) (harqRateFactor (m + 1)) := by
  have hstrict : StrictMonoOn (deriv (harqRateFactor (m + 1))) (interior (Ici 0)) := by
    rw [funext (deriv_harqRateFactor m)]
    exact (strictMonoOn_harqRateFactorFirstDeriv m).mono interior_subset
  exact hstrict.strictConvexOn_of_deriv (convex_Ici 0)
    (differentiable_harqRateFactor m).continuous.continuousOn

/-- Integral representation of `harqRateFactor (m + 1) R`:
`𝒢_{m + 1}(2 ^ R) = ∫ t in 0..R, harqRateFactorFirstDeriv (m + 1) t`. -/
theorem harqRateFactor_eq_intervalIntegral (m : ℕ) (R : ℝ) :
    harqRateFactor (m + 1) R = ∫ t in (0 : ℝ)..R, harqRateFactorFirstDeriv (m + 1) t := by
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := harqRateFactor (m + 1)) (f' := harqRateFactorFirstDeriv (m + 1))
    (fun x _ ↦ hasDerivAt_harqRateFactor m x)
    ((differentiable_harqRateFactorFirstDeriv m).continuous.intervalIntegrable 0 R)
  rw [hFTC, harqRateFactor_zero, sub_zero]

/-- Round-monotonicity of the rate factor (Fig. 2): for `0 ≤ R` with `R * ln 2 ≤ m + 1`,
increasing the number of HARQ rounds from `K = m + 1` to `K + 1 = m + 2` decreases the rate factor
`𝒢_{m + 2}(2 ^ R) ≤ 𝒢_{m + 1}(2 ^ R)`. -/
theorem harqRateFactor_succ_le (m : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (hbound : R * Real.log 2 ≤ (m + 1 : ℝ)) :
    harqRateFactor (m + 2) R ≤ harqRateFactor (m + 1) R := by
  let g : ℝ → ℝ := fun x ↦ harqRateFactor (m + 2) x - harqRateFactor (m + 1) x
  let g' : ℝ → ℝ := fun x ↦ harqRateFactorFirstDeriv (m + 2) x - harqRateFactorFirstDeriv (m + 1) x
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (g' x) x := fun x ↦
    (hasDerivAt_harqRateFactor (m + 1) x).sub (hasDerivAt_harqRateFactor m x)
  have hg_anti : AntitoneOn g (Icc 0 R) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 R)
      (fun x _ ↦ (hg_deriv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hg_deriv x).hasDerivWithinAt) ?_
    intro x hx
    rw [interior_Icc, mem_Ioo] at hx
    dsimp [g']
    rw [harqRateFactorFirstDeriv_def (m + 2) x, harqRateFactorFirstDeriv_def (m + 1) x]
    have hsub1 : m + 1 - 1 = m := rfl
    have hsub2 : m + 2 - 1 = m + 1 := rfl
    rw [hsub1, hsub2]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h2x : 0 < (2 : ℝ) ^ x := Real.rpow_pos_of_pos (by norm_num) x
    have hx_le : x * Real.log 2 ≤ ((m + 1 : ℕ) : ℝ) := by
      have : x * Real.log 2 ≤ R * Real.log 2 :=
        mul_le_mul_of_nonneg_right hx.2.le hlog2.le
      exact this.trans (by exact_mod_cast hbound)
    have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hpow : (x * Real.log 2) ^ (m + 1) = (x * Real.log 2) ^ m * (x * Real.log 2) :=
      pow_succ (x * Real.log 2) m
    have hdiv : (x * Real.log 2) / ((m + 1 : ℕ) : ℝ) ≤ 1 :=
      (div_le_one (by positivity)).mpr hx_le
    have hnonneg : 0 ≤ Real.log 2 * (x * Real.log 2) ^ m / (m.factorial : ℝ) * (2 : ℝ) ^ x := by
      have : 0 ≤ x := hx.1.le
      positivity
    calc Real.log 2 * (x * Real.log 2) ^ (m + 1) / ((m + 1).factorial : ℝ) * (2 : ℝ) ^ x -
          Real.log 2 * (x * Real.log 2) ^ m / (m.factorial : ℝ) * (2 : ℝ) ^ x
        = (Real.log 2 * (x * Real.log 2) ^ m / (m.factorial : ℝ) * (2 : ℝ) ^ x) *
            ((x * Real.log 2) / ((m + 1 : ℕ) : ℝ) - 1) := by
          rw [hfac, hpow]
          ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hnonneg (sub_nonpos.mpr hdiv)
  have hle : g R ≤ g 0 := hg_anti ⟨le_rfl, hR⟩ ⟨hR, le_rfl⟩ hR
  dsimp [g] at hle
  rw [harqRateFactor_zero, harqRateFactor_zero, sub_self] at hle
  exact sub_nonpos.mp hle

/-! ### Section IV-B.3 & Fig. 3: Effect of Time Correlation on `harqCorrLossFactor` -/

/-- At zero time correlation `ρ = 0` and positive delay `1 ≤ δ`, the time-correlation loss factor
equals `1`: `ℓ(0, K) = 1`. -/
@[simp]
theorem harqCorrLossFactor_zero_corr (K : ℕ) {δ : ℕ} (hδ : 1 ≤ δ) :
    harqCorrLossFactor K 0 δ = 1 := by
  simp [harqCorrLossFactor_def, hδ]

/-- For a single round `K = 1` with `|ρ| < 1` and `1 ≤ δ`, the time-correlation loss factor is
identically `1`: `ℓ(ρ, 1) = 1`. -/
theorem harqCorrLossFactor_one {ρ : ℝ} {δ : ℕ} (hρ : |ρ| < 1) (hδ : 1 ≤ δ) :
    harqCorrLossFactor 1 ρ δ = 1 := by
  rw [harqCorrLossFactor_def, Fin.sum_univ_one, Fin.prod_univ_one, harqWeightRatio_def]
  have h1sub : 1 - harqCorrSq ρ δ 0 ≠ 0 := (one_sub_harqCorrSq_pos hρ hδ 0).ne'
  field_simp [h1sub]
  ring

private theorem prod_one_sub_harqCorrSq_le_one {K : ℕ} {ρ : ℝ} {δ : ℕ}
    (hρ : |ρ| < 1) (hδ : 1 ≤ δ) (s : Finset (Fin K)) :
    ∏ k ∈ s, (1 - harqCorrSq ρ δ k) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : 1 - harqCorrSq ρ δ a ≤ 1 := sub_le_self 1 (harqCorrSq_nonneg ρ δ a)
    have hP_nn : 0 ≤ ∏ k ∈ s, (1 - harqCorrSq ρ δ k) :=
      Finset.prod_nonneg fun k _ ↦ (one_sub_harqCorrSq_pos hρ hδ k).le
    calc (1 - harqCorrSq ρ δ a) * ∏ k ∈ s, (1 - harqCorrSq ρ δ k)
        ≤ 1 * ∏ k ∈ s, (1 - harqCorrSq ρ δ k) := mul_le_mul_of_nonneg_right h1 hP_nn
      _ ≤ 1 := by linarith

private theorem harqCorrLossFactor_finset_le_one {K : ℕ} {ρ : ℝ} {δ : ℕ}
    (hρ : |ρ| < 1) (hδ : 1 ≤ δ) (s : Finset (Fin K)) :
    (1 + ∑ k ∈ s, harqWeightRatio ρ δ k) * ∏ k ∈ s, (1 - harqCorrSq ρ δ k) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    set q : ℝ := harqCorrSq ρ δ a
    set S : ℝ := ∑ k ∈ s, harqWeightRatio ρ δ k
    set P : ℝ := ∏ k ∈ s, (1 - harqCorrSq ρ δ k)
    have hq_nn : 0 ≤ q := harqCorrSq_nonneg ρ δ a
    have h1q_pos : 0 < 1 - q := one_sub_harqCorrSq_pos hρ hδ a
    have hP_le : P ≤ 1 := prod_one_sub_harqCorrSq_le_one hρ hδ s
    have hrew : (1 + (harqWeightRatio ρ δ a + S)) * ((1 - q) * P) =
        (1 - q) * ((1 + S) * P) + q * P := by
      dsimp [q]
      rw [harqWeightRatio_def]
      have hne : 1 - harqCorrSq ρ δ a ≠ 0 := h1q_pos.ne'
      field_simp [hne]
      ring
    rw [hrew]
    calc (1 - q) * ((1 + S) * P) + q * P
        ≤ (1 - q) * 1 + q * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left ih h1q_pos.le)
            (mul_le_mul_of_nonneg_left hP_le hq_nn)
      _ = 1 := by ring

/-- For `|ρ| < 1` and `1 ≤ δ`, the time-correlation loss factor satisfies
`harqCorrLossFactor K ρ δ ≤ 1 = harqCorrLossFactor K 0 δ`. -/
theorem harqCorrLossFactor_le_one (K : ℕ) {ρ : ℝ} {δ : ℕ} (hρ : |ρ| < 1) (hδ : 1 ≤ δ) :
    harqCorrLossFactor K ρ δ ≤ 1 := by
  rw [harqCorrLossFactor_def]
  exact harqCorrLossFactor_finset_le_one hρ hδ Finset.univ

/-- Time correlation degrades (increases) the asymptotic outage probability relative to
independent Rayleigh fading (`ρ = 0`) for any `1 ≤ K`, `0 ≤ R`, positive transmit powers, nonzero
channel variances, `|ρ| < 1`, and `1 ≤ δ`. -/
theorem harqAsymptoticOutageProb_zero_corr_le {K : ℕ} (hK : 1 ≤ K) {P σ : Fin K → ℝ}
    (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0) {ρ : ℝ} {δ : ℕ} (hρ : |ρ| < 1) (hδ : 1 ≤ δ)
    {R : ℝ} (hR : 0 ≤ R) :
    harqAsymptoticOutageProb P σ 0 δ R ≤ harqAsymptoticOutageProb P σ ρ δ R := by
  rw [harqAsymptoticOutageProb_def, harqAsymptoticOutageProb_def,
    harqCorrLossFactor_zero_corr K hδ, inv_one, mul_one]
  have hrate : 0 ≤ harqRatePolynomial K ((2 : ℝ) ^ R) := harqRateFactor_nonneg hK hR
  have hP_pos : 0 < harqPowerProduct P := harqPowerProduct_pos hP
  have hσ_pos : 0 < ∏ k : Fin K, (σ k) ^ 2 :=
    Finset.prod_pos fun k _ ↦ sq_pos_of_ne_zero (hσ k)
  have hinv_nn : 0 ≤ (harqPowerProduct P * ∏ k : Fin K, (σ k) ^ 2)⁻¹ :=
    inv_nonneg.mpr (mul_pos hP_pos hσ_pos).le
  have hone_le_inv : 1 ≤ (harqCorrLossFactor K ρ δ)⁻¹ :=
    (one_le_inv₀ (harqCorrLossFactor_pos K hρ hδ)).mpr (harqCorrLossFactor_le_one K hρ hδ)
  refine mul_le_mul_of_nonneg_right ?_ hinv_nn
  exact le_mul_of_one_le_right hrate hone_le_inv

/-! ### Section V: Finite Series Truncation, Exponential Truncation Error Bound & Convergence -/

/-- The finite set of multi-indices `l : Fin K → ℕ` of total degree `∑ k, l_k ≤ N` used to truncate
the negative-multinomial series in Section V. -/
def harqTruncationFinset (K N : ℕ) : Finset (Fin K → ℕ) :=
  (Fintype.piFinset (fun _ : Fin K ↦ Finset.range (N + 1))).filter
    (fun l ↦ ∑ k : Fin K, l k ≤ N)

/-- Unfolds `harqTruncationFinset`. -/
theorem harqTruncationFinset_def (K N : ℕ) :
    harqTruncationFinset K N =
      (Fintype.piFinset (fun _ : Fin K ↦ Finset.range (N + 1))).filter
        (fun l ↦ ∑ k : Fin K, l k ≤ N) := by
  rfl

/-- Membership characterization for `harqTruncationFinset`: a multi-index `l : Fin K → ℕ` belongs to
`harqTruncationFinset K N` if and only if `∑ k, l_k ≤ N`. -/
@[simp]
theorem mem_harqTruncationFinset {K N : ℕ} {l : Fin K → ℕ} :
    l ∈ harqTruncationFinset K N ↔ ∑ k : Fin K, l k ≤ N := by
  rw [harqTruncationFinset_def, Finset.mem_filter, Fintype.mem_piFinset]
  simp only [Finset.mem_range, and_iff_right_iff_imp]
  intro hsum k
  have hle : l k ≤ ∑ i : Fin K, l i :=
    Finset.single_le_sum (fun i _ ↦ Nat.zero_le (l i)) (Finset.mem_univ k)
  omega

/-- Monotonicity of `harqTruncationFinset` with respect to the truncation order `N`. -/
theorem harqTruncationFinset_mono {K N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) :
    harqTruncationFinset K N₁ ⊆ harqTruncationFinset K N₂ := by
  intro l hl
  rw [mem_harqTruncationFinset] at hl ⊢
  exact hl.trans hN

/-- At truncation order `N = 0`, `harqTruncationFinset K 0` consists solely of the zero multi-index
`0 : Fin K → ℕ`. -/
@[simp]
theorem harqTruncationFinset_zero (K : ℕ) :
    harqTruncationFinset K 0 = {0} := by
  ext l
  simp only [mem_harqTruncationFinset, Finset.mem_singleton, Nat.le_zero,
    Finset.sum_eq_zero_iff, Finset.mem_univ, forall_true_left]
  exact ⟨fun h ↦ funext h, fun h k ↦ by rw [h]; rfl⟩

/-- The finite set of homogeneous multi-indices `l : Fin K → ℕ` of exact total degree
`∑ k, l_k = t`. -/
def harqHomogeneousFinset (K t : ℕ) : Finset (Fin K → ℕ) :=
  (Fintype.piFinset (fun _ : Fin K ↦ Finset.range (t + 1))).filter
    (fun l ↦ ∑ k : Fin K, l k = t)

/-- Unfolds `harqHomogeneousFinset`. -/
theorem harqHomogeneousFinset_def (K t : ℕ) :
    harqHomogeneousFinset K t =
      (Fintype.piFinset (fun _ : Fin K ↦ Finset.range (t + 1))).filter
        (fun l ↦ ∑ k : Fin K, l k = t) := by
  rfl

/-- Membership characterization for `harqHomogeneousFinset`: `l ∈ harqHomogeneousFinset K t` if and
only if `∑ k, l_k = t`. -/
@[simp]
theorem mem_harqHomogeneousFinset {K t : ℕ} {l : Fin K → ℕ} :
    l ∈ harqHomogeneousFinset K t ↔ ∑ k : Fin K, l k = t := by
  rw [harqHomogeneousFinset_def, Finset.mem_filter, Fintype.mem_piFinset]
  simp only [Finset.mem_range, and_iff_right_iff_imp]
  intro hsum k
  have hle : l k ≤ ∑ i : Fin K, l i :=
    Finset.single_le_sum (fun i _ ↦ Nat.zero_le (l i)) (Finset.mem_univ k)
  omega

/-- `harqHomogeneousFinset K t` coincides with `Finset.piAntidiag Finset.univ t`. -/
theorem harqHomogeneousFinset_eq_piAntidiag (K t : ℕ) :
    harqHomogeneousFinset K t = Finset.piAntidiag Finset.univ t := by
  ext l
  simp [mem_harqHomogeneousFinset, Finset.mem_piAntidiag]

/-- `harqTruncationFinset K N` decomposes as the disjoint union of the homogeneous multi-index sets
`harqHomogeneousFinset K t` for `0 ≤ t ≤ N`. -/
theorem harqTruncationFinset_eq_biUnion_harqHomogeneousFinset (K N : ℕ) :
    harqTruncationFinset K N =
      (Finset.range (N + 1)).biUnion (harqHomogeneousFinset K) := by
  ext l
  simp only [mem_harqTruncationFinset, Finset.mem_biUnion, Finset.mem_range,
    mem_harqHomogeneousFinset]
  exact ⟨fun h ↦ ⟨∑ k : Fin K, l k, Nat.lt_succ_of_le h, rfl⟩,
    fun ⟨t, ht, hsum⟩ ↦ by omega⟩

/-- The homogeneous multi-index sets `harqHomogeneousFinset K t` are pairwise disjoint for distinct
degrees `t`. -/
theorem pairwiseDisjoint_harqHomogeneousFinset (K : ℕ) :
    (Set.univ : Set ℕ).PairwiseDisjoint (harqHomogeneousFinset K) := by
  intro t₁ _ t₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro l hl₁ hl₂
  rw [mem_harqHomogeneousFinset] at hl₁ hl₂
  exact hne (hl₁.symm.trans hl₂)

/-- Expresses `harqWeight ρ δ l` in terms of the multinomial coefficient
`Nat.multinomial Finset.univ l`. -/
theorem harqWeight_eq_mul_multinomial {K : ℕ} (ρ : ℝ) (δ : ℕ) (l : Fin K → ℕ) :
    harqWeight ρ δ l =
      harqSuccessWeight K ρ δ *
        ((Nat.multinomial Finset.univ l : ℝ) * ∏ k : Fin K, harqCatWeight ρ δ k ^ l k) := by
  rw [harqWeight_def, Finset.prod_div_distrib]
  have hspec : ((∏ k : Fin K, (l k).factorial : ℕ) : ℝ) * (Nat.multinomial Finset.univ l : ℝ) =
      ((∑ k : Fin K, l k).factorial : ℝ) := by
    exact_mod_cast Nat.multinomial_spec Finset.univ l
  have hprod_ne : (∏ k : Fin K, ((l k).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (l k))
  rw [← hspec, Nat.cast_prod]
  field_simp [hprod_ne]

/-- The sum of the negative-multinomial weights `harqWeight ρ δ l` over all multi-indices of exact
total degree `∑ k, l_k = t` equals `harqSuccessWeight K ρ δ * (∑ k, harqCatWeight ρ δ k) ^ t`. -/
theorem sum_harqHomogeneousFinset_harqWeight (K : ℕ) (ρ : ℝ) (δ t : ℕ) :
    ∑ l ∈ harqHomogeneousFinset K t, harqWeight ρ δ l =
      harqSuccessWeight K ρ δ * (∑ k : Fin K, harqCatWeight ρ δ k) ^ t := by
  rw [harqHomogeneousFinset_eq_piAntidiag,
    Finset.sum_pow_eq_sum_piAntidiag Finset.univ (harqCatWeight ρ δ) t, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  exact harqWeight_eq_mul_multinomial ρ δ l

/-- Exact closed-form formula for the truncated negative-multinomial weight sum of order `N`:
`∑_{∑ l_k ≤ N} W_l = 1 - (∑ k, w_k) ^ (N + 1)`. -/
theorem sum_harqTruncationFinset_harqWeight {K : ℕ} {ρ : ℝ} {δ : ℕ}
    (hρ : |ρ| < 1) (hδ : 1 ≤ δ) (N : ℕ) :
    ∑ l ∈ harqTruncationFinset K N, harqWeight ρ δ l =
      1 - (∑ k : Fin K, harqCatWeight ρ δ k) ^ (N + 1) := by
  have hdisj : ((Finset.range (N + 1) : Set ℕ)).PairwiseDisjoint (harqHomogeneousFinset K) :=
    (pairwiseDisjoint_harqHomogeneousFinset K).subset (Set.subset_univ _)
  rw [harqTruncationFinset_eq_biUnion_harqHomogeneousFinset, Finset.sum_biUnion hdisj]
  simp_rw [sum_harqHomogeneousFinset_harqWeight, ← Finset.mul_sum]
  have hp₀ : harqSuccessWeight K ρ δ = 1 - ∑ k : Fin K, harqCatWeight ρ δ k := by
    linarith [harqSuccessWeight_add_sum_harqCatWeight (K := K) hρ hδ]
  rw [hp₀, mul_comm, geom_sum_mul_neg]

/-- The tail mass `1 - ∑_{∑ l_k ≤ N} W_l` outside the order-`N` truncation finset equals
`(∑ k, harqCatWeight ρ δ k) ^ (N + 1)`. -/
theorem one_sub_sum_harqTruncationFinset_harqWeight {K : ℕ} {ρ : ℝ} {δ : ℕ}
    (hρ : |ρ| < 1) (hδ : 1 ≤ δ) (N : ℕ) :
    1 - ∑ l ∈ harqTruncationFinset K N, harqWeight ρ δ l =
      (∑ k : Fin K, harqCatWeight ρ δ k) ^ (N + 1) := by
  rw [sum_harqTruncationFinset_harqWeight hρ hδ N, sub_sub_cancel]

/-- The order-`N` truncated outage probability `p̃_{out, K}^{(N)}`, obtained by restricting the
negative-multinomial mixture series to multi-indices with `∑ k, l_k ≤ N`. -/
def harqTruncatedOutageProb {K : ℕ} (P σ : Fin K → ℝ) (ρ : ℝ) (δ N : ℕ) (R : ℝ) : ℝ :=
  ∑ l ∈ harqTruncationFinset K N,
    harqWeight ρ δ l * harqShiftedGammaProdCDF (harqScale P σ ρ δ) l ((2 : ℝ) ^ R)

/-- Unfolds `harqTruncatedOutageProb`. -/
theorem harqTruncatedOutageProb_def {K : ℕ} (P σ : Fin K → ℝ) (ρ : ℝ) (δ N : ℕ) (R : ℝ) :
    harqTruncatedOutageProb P σ ρ δ N R =
      ∑ l ∈ harqTruncationFinset K N,
        harqWeight ρ δ l * harqShiftedGammaProdCDF (harqScale P σ ρ δ) l ((2 : ℝ) ^ R) := by
  rfl

/-- At truncation order `N = 0`, `harqTruncatedOutageProb` reduces to the single leading `l = 0`
term `W_0 F_{A_0}(2 ^ R)`. -/
@[simp]
theorem harqTruncatedOutageProb_zero_order {K : ℕ} (P σ : Fin K → ℝ) (ρ : ℝ) (δ : ℕ) (R : ℝ) :
    harqTruncatedOutageProb P σ ρ δ 0 R =
      harqSuccessWeight K ρ δ * harqShiftedGammaProdCDF (harqScale P σ ρ δ) 0 ((2 : ℝ) ^ R) := by
  simp [harqTruncatedOutageProb_def]

/-- For `|ρ| < 1` and `1 ≤ δ`, `harqTruncatedOutageProb` is nonnegative. -/
theorem harqTruncatedOutageProb_nonneg {K : ℕ} (P σ : Fin K → ℝ) {ρ : ℝ} {δ : ℕ}
    (hρ : |ρ| < 1) (hδ : 1 ≤ δ) (N : ℕ) (R : ℝ) :
    0 ≤ harqTruncatedOutageProb P σ ρ δ N R := by
  rw [harqTruncatedOutageProb_def]
  refine Finset.sum_nonneg fun l _ ↦ ?_
  exact mul_nonneg (harqWeight_nonneg hρ hδ l) (harqShiftedGammaProdCDF_nonneg _ l _)

/-- `harqTruncatedOutageProb` is monotone nondecreasing in the truncation order `N`. -/
theorem harqTruncatedOutageProb_mono {K : ℕ} (P σ : Fin K → ℝ) {ρ : ℝ} {δ : ℕ}
    (hρ : |ρ| < 1) (hδ : 1 ≤ δ) {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) (R : ℝ) :
    harqTruncatedOutageProb P σ ρ δ N₁ R ≤ harqTruncatedOutageProb P σ ρ δ N₂ R := by
  rw [harqTruncatedOutageProb_def, harqTruncatedOutageProb_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg (harqTruncationFinset_mono hN) fun l _ _ ↦ ?_
  exact mul_nonneg (harqWeight_nonneg hρ hδ l) (harqShiftedGammaProdCDF_nonneg _ l _)

/-- The truncated outage probability `harqTruncatedOutageProb` is a lower bound on the exact outage
probability `harqOutageProb`. -/
theorem harqTruncatedOutageProb_le_harqOutageProb {K : ℕ} (hK : 1 ≤ K) {P σ : Fin K → ℝ} {ρ : ℝ}
    {δ : ℕ} (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0) (hρ : |ρ| < 1) (hδ : 1 ≤ δ) (N : ℕ)
    (R : ℝ) :
    harqTruncatedOutageProb P σ ρ δ N R ≤ harqOutageProb P σ ρ δ R := by
  rw [harqTruncatedOutageProb_def, harqOutageProb_eq_tsum hK hP hσ hρ hδ R]
  exact (summable_harqWeight_mul_harqShiftedGammaProdCDF hP hσ hρ hδ ((2 : ℝ) ^ R)).sum_le_tsum
    (harqTruncationFinset K N) fun l _ ↦
      mul_nonneg (harqWeight_nonneg hρ hδ l) (harqShiftedGammaProdCDF_nonneg _ l _)

/-- The truncation error `harqOutageProb - harqTruncatedOutageProb` is bounded above by the tail
weight sum `1 - ∑_{∑ l_k ≤ N} W_l`. -/
theorem harqOutageProb_sub_harqTruncatedOutageProb_le {K : ℕ} (hK : 1 ≤ K) {P σ : Fin K → ℝ}
    {ρ : ℝ} {δ : ℕ} (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0) (hρ : |ρ| < 1) (hδ : 1 ≤ δ) (N : ℕ)
    (R : ℝ) :
    harqOutageProb P σ ρ δ R - harqTruncatedOutageProb P σ ρ δ N R ≤
      1 - ∑ l ∈ harqTruncationFinset K N, harqWeight ρ δ l := by
  have hΩ : ∀ k, 0 < harqScale P σ ρ δ k := fun k ↦ harqScale_pos (hP k) (hσ k) hρ hδ
  have hg : Summable (harqWeight ρ δ : (Fin K → ℕ) → ℝ) := summable_harqWeight hρ hδ
  have hf : Summable (fun l : Fin K → ℕ ↦
      harqWeight ρ δ l * harqShiftedGammaProdCDF (harqScale P σ ρ δ) l ((2 : ℝ) ^ R)) :=
    summable_harqWeight_mul_harqShiftedGammaProdCDF hP hσ hρ hδ ((2 : ℝ) ^ R)
  have hdiff_nn : ∀ l : Fin K → ℕ,
      0 ≤ harqWeight ρ δ l -
        harqWeight ρ δ l * harqShiftedGammaProdCDF (harqScale P σ ρ δ) l ((2 : ℝ) ^ R) := by
    intro l
    rw [sub_nonneg]
    calc harqWeight ρ δ l * harqShiftedGammaProdCDF (harqScale P σ ρ δ) l ((2 : ℝ) ^ R)
        ≤ harqWeight ρ δ l * 1 :=
          mul_le_mul_of_nonneg_left (harqShiftedGammaProdCDF_le_one hΩ l _)
            (harqWeight_nonneg hρ hδ l)
      _ = harqWeight ρ δ l := mul_one _
  have hsum_le := (hg.sub hf).sum_le_tsum (harqTruncationFinset K N) (fun l _ ↦ hdiff_nn l)
  rw [Finset.sum_sub_distrib, hg.tsum_sub hf, tsum_harqWeight hρ hδ,
    ← harqOutageProb_eq_tsum hK hP hσ hρ hδ R, ← harqTruncatedOutageProb_def] at hsum_le
  linarith

/-- Explicit exponential upper bound on the series truncation error of order `N`:
`p_{out, K} - p̃_{out, K}^{(N)} ≤ (∑ k, w_k) ^ (N + 1)`. -/
theorem harqOutageProb_sub_harqTruncatedOutageProb_le_pow {K : ℕ} (hK : 1 ≤ K) {P σ : Fin K → ℝ}
    {ρ : ℝ} {δ : ℕ} (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0) (hρ : |ρ| < 1) (hδ : 1 ≤ δ) (N : ℕ)
    (R : ℝ) :
    harqOutageProb P σ ρ δ R - harqTruncatedOutageProb P σ ρ δ N R ≤
      (∑ k : Fin K, harqCatWeight ρ δ k) ^ (N + 1) := by
  rw [← one_sub_sum_harqTruncationFinset_harqWeight hρ hδ N]
  exact harqOutageProb_sub_harqTruncatedOutageProb_le hK hP hσ hρ hδ N R

/-- For `|ρ| < 1` and `1 ≤ δ`, the sum of category weights `∑ k, harqCatWeight ρ δ k` lies strictly
below `1`. -/
theorem sum_harqCatWeight_lt_one {K : ℕ} {ρ : ℝ} {δ : ℕ} (hρ : |ρ| < 1) (hδ : 1 ≤ δ) :
    ∑ k : Fin K, harqCatWeight ρ δ k < 1 := by
  have hp₀ : 0 < harqSuccessWeight K ρ δ := harqSuccessWeight_pos K hρ hδ
  linarith [harqSuccessWeight_add_sum_harqCatWeight (K := K) hρ hδ]

/-- As the truncation order `N → ∞`, the truncated outage probability
`harqTruncatedOutageProb P σ ρ δ N R` converges to the exact outage probability
`harqOutageProb P σ ρ δ R`. -/
theorem tendsto_harqTruncatedOutageProb_atTop {K : ℕ} (hK : 1 ≤ K) {P σ : Fin K → ℝ} {ρ : ℝ}
    {δ : ℕ} (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0) (hρ : |ρ| < 1) (hδ : 1 ≤ δ) (R : ℝ) :
    Tendsto (fun N : ℕ ↦ harqTruncatedOutageProb P σ ρ δ N R)
      atTop (𝓝 (harqOutageProb P σ ρ δ R)) := by
  have hq_nn : 0 ≤ ∑ k : Fin K, harqCatWeight ρ δ k :=
    Finset.sum_nonneg fun k _ ↦ harqCatWeight_nonneg hρ hδ k
  have hq_lt : ∑ k : Fin K, harqCatWeight ρ δ k < 1 := sum_harqCatWeight_lt_one hρ hδ
  have hpow_zero :
      Tendsto (fun N : ℕ ↦ (∑ k : Fin K, harqCatWeight ρ δ k) ^ (N + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt).comp (tendsto_add_atTop_nat 1)
  have hdiff_zero :
      Tendsto (fun N : ℕ ↦ harqOutageProb P σ ρ δ R - harqTruncatedOutageProb P σ ρ δ N R)
        atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow_zero
      (fun N ↦ sub_nonneg.mpr (harqTruncatedOutageProb_le_harqOutageProb hK hP hσ hρ hδ N R))
      (fun N ↦ harqOutageProb_sub_harqTruncatedOutageProb_le_pow hK hP hσ hρ hδ N R)
  have hsub := tendsto_const_nhds (x := harqOutageProb P σ ρ δ R).sub hdiff_zero
  simpa using hsub

/-! ### Section V: Concrete 4-Round HARQ-IR Numerical Benchmark Instantiation -/

/-- Closed-form evaluation of the 4-round rate factor `𝒢_4(2 ^ 2)` at target transmission rate
`R = 2` bps/Hz from Section V (`K = 4`, `R = 2`). -/
theorem harqRateFactor_four_two :
    harqRateFactor 4 2 =
      1 + 4 * ((2 * Real.log 2) ^ 3 / 6 - (2 * Real.log 2) ^ 2 / 2 + 2 * Real.log 2 - 1) := by
  rw [harqRateFactor_succ_eq 3 2]
  simp [Finset.sum_range_succ, Nat.factorial]
  ring

/-- Concrete non-vacuity and Section V benchmark theorem (`K = 4` rounds, unit channel variances
`σ_k = 1`, transmit power `P_k = 10`, correlation `ρ = 1 / 2`, delay `δ = 1`, rate `R = 2` bps/Hz,
truncation order `N = 3`): the asymptotic outage probability is strictly positive, the zero
correlation asymptotic outage probability is a lower bound, and the order-`3` truncation error is
at most `(∑ k : Fin 4, harqCatWeight (1 / 2) 1 k) ^ 4`. -/
theorem harqBenchmarkFourRound_asymptoticOutageProb_pos :
    let P : Fin 4 → ℝ := fun _ ↦ 10
    let σ : Fin 4 → ℝ := fun _ ↦ 1
    0 < harqAsymptoticOutageProb P σ (1 / 2) 1 2 ∧
      harqAsymptoticOutageProb P σ 0 1 2 ≤ harqAsymptoticOutageProb P σ (1 / 2) 1 2 ∧
      harqOutageProb P σ (1 / 2) 1 2 - harqTruncatedOutageProb P σ (1 / 2) 1 3 2 ≤
        (∑ k : Fin 4, harqCatWeight (1 / 2) 1 k) ^ 4 := by
  dsimp only
  have hP : ∀ k : Fin 4, 0 < (10 : ℝ) := fun _ ↦ by norm_num
  have hσ : ∀ k : Fin 4, (1 : ℝ) ≠ 0 := fun _ ↦ one_ne_zero
  have hρ : |(1 / 2 : ℝ)| < 1 := by norm_num
  have hδ : 1 ≤ (1 : ℕ) := le_rfl
  refine ⟨?_,
    harqAsymptoticOutageProb_zero_corr_le (by decide) hP hσ hρ hδ (by norm_num),
    harqOutageProb_sub_harqTruncatedOutageProb_le_pow (by decide : 1 ≤ 4) hP hσ hρ hδ 3 2⟩
  rw [harqAsymptoticOutageProb_def]
  have hrate : 0 < harqRatePolynomial 4 ((2 : ℝ) ^ (2 : ℝ)) :=
    harqRateFactor_pos (by decide) (by norm_num)
  have hℓ : 0 < harqCorrLossFactor 4 (1 / 2) 1 := harqCorrLossFactor_pos 4 hρ hδ
  have hP_prod : 0 < harqPowerProduct (fun _ : Fin 4 ↦ (10 : ℝ)) := harqPowerProduct_pos hP
  have hσ_prod : 0 < ∏ _k : Fin 4, (1 : ℝ) ^ 2 := by simp
  positivity

end Papers.arxiv_2209_12975
