module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanchaloem Wunkaew, Yuqing Liu, Kirill V.
   Golubnichiy, "Using the Newton-Raphson Method with Automatic Differentiation to Numerically
   Solve Implied Volatility of Stock Option through Binomial Model", arXiv:2207.09033,
   https://arxiv.org/abs/2207.09033. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Finance.BinomialModel.Basic
public import PaperLib.Probability.Finance.BinomialModel.Hedging
public import PaperLib.Probability.Finance.BinomialModel.OptionPricing
public import TauCeti.Probability.BrownianMotion.Geometric.Basic

/-!
# Binomial Option Pricing Model and Zero-Rate Implied Volatility Underestimation

This module formalizes the binomial option pricing model, multi-step lattice backward induction,
in-the-money threshold decomposition, volatility sign-flip symmetry, zero-rate implied volatility
underestimation, and geometric Brownian motion log-step matching from Wunkaew, Liu, and Golubnichiy
(`arXiv:2207.09033`), building on `PaperLib.Probability.Finance.BinomialModel` and
`TauCeti.Probability.BrownianMotion.Geometric.Basic`:

1. **Binomial step parameters and risk-neutral probabilities**: multiplicative step factors
   `binomUp` (`u = exp(σ √dt)`), `binomDown` (`d = exp(-σ √dt)`), gross riskless factor
   `binomGrossRate` (`R = exp(r dt)`), exact Cox--Ross--Rubinstein up-probability `crrUpProb`,
   and the paper's linearized up-probability `paperLinearUpProb` (`1 / 2 + r √dt / (2 σ)`),
   with no-arbitrage bounds `binomDown_lt_grossRate_lt_binomUp`, `crrUpProb_mem_Ioo`, and
   `crrUpProb_martingale`.
2. **Multi-step lattice backward induction and option valuation**: backward recursion
   `latticeBackwardPrice`, CRR option prices `crrBinomCallPrice` and `crrBinomPutPrice`, the
   paper's linearized-probability lattice call price `paperBinomCallPrice` and
   ten-layer specialization `paperTenLayerCallPrice`, equivalence with
   `ProbabilityTheory.crrValueProcess` (`latticeBackwardPrice_eq_crrValueProcess`), closed-form
   binomial expansion `latticeBackwardPrice_zero_eq_sum`, and exact single-step recovery
   `paperSingleStepCallPrice_eq`.
3. **In-the-money threshold and two-tail decomposition**: critical up-move threshold
   `itmThreshold`, equivalence `crrTerminalStock_gt_iff`, tail sums `binomStockTail` and
   `binomBondTail`, and two-tail decomposition `crrCallPrice_eq_sub_tails`.
4. **Volatility reflection symmetry and zero-rate underestimation**: reflection identities under
   `σ ↦ -σ`, binomial expectation monotonicity `binomialSum_mono_prob` and
   `binomialSum_strictMono_prob`, zero-rate price dominance
   `crrBinomCallPrice_le_paperBinomCallPrice_zero_rate` and
   `crrBinomCallPrice_lt_paperBinomCallPrice_zero_rate`, monotonicity
   `monoOn_paperBinomCallPrice_zero_rate`, implied-volatility underestimation
   `paperImpliedVol_lt_crrImpliedVol`, and concrete multi-layer witnesses.
5. **Geometric Brownian motion log-step matching and linearized probability breakdown**:
   logarithmic step increments `log_binomUp_eq` and `log_binomDown_eq`, CRR log-return second
   moment matching `crr_log_return_second_moment`, exact pathwise log-increment identity
   `geometricBrownianMotion_log_increment` for `TauCeti.Probability.geometricBrownianMotion`, and
   breakdown `paperLinearUpProb_not_mem_Icc` of `paperLinearUpProb` outside `[0, 1]` when
   `σ < |r| * √dt`.

## Main declarations

* `Papers.«arxiv-2207.09033».binomUp`, `Papers.«arxiv-2207.09033».binomDown`,
  `Papers.«arxiv-2207.09033».binomGrossRate`, `Papers.«arxiv-2207.09033».crrUpProb`,
  `Papers.«arxiv-2207.09033».paperLinearUpProb`: step factors and risk-neutral probabilities.
* `Papers.«arxiv-2207.09033».latticeBackwardPrice`,
  `Papers.«arxiv-2207.09033».crrBinomCallPrice`, `Papers.«arxiv-2207.09033».crrBinomPutPrice`,
  `Papers.«arxiv-2207.09033».paperBinomCallPrice`,
  `Papers.«arxiv-2207.09033».paperTenLayerCallPrice`: backward lattice valuation and call/put
  prices.
* `Papers.«arxiv-2207.09033».itmThreshold`, `Papers.«arxiv-2207.09033».binomStockTail`,
  `Papers.«arxiv-2207.09033».binomBondTail`, `Papers.«arxiv-2207.09033».crrCallPrice_eq_sub_tails`:
  in-the-money cutoff and two-tail decomposition.
* `Papers.«arxiv-2207.09033».binomialSum_mono_prob`,
  `Papers.«arxiv-2207.09033».crrBinomCallPrice_lt_paperBinomCallPrice_zero_rate`,
  `Papers.«arxiv-2207.09033».monoOn_paperBinomCallPrice_zero_rate`,
  `Papers.«arxiv-2207.09033».paperImpliedVol_lt_crrImpliedVol`: stochastic dominance and zero-rate
  implied volatility underestimation.
* `Papers.«arxiv-2207.09033».log_binomUp_eq`, `Papers.«arxiv-2207.09033».log_binomDown_eq`,
  `Papers.«arxiv-2207.09033».crr_log_return_second_moment`,
  `Papers.«arxiv-2207.09033».geometricBrownianMotion_log_increment`,
  `Papers.«arxiv-2207.09033».paperLinearUpProb_not_mem_Icc`: CRR log-step variance matching,
  geometric Brownian motion log-increment identity, and linearized probability range breakdown.

## Source correspondence

Corresponds to `main.tex`:
* Section *Binomial Model*: `binomUp`, `binomDown`, `binomGrossRate`, `crrUpProb`,
  `paperLinearUpProb`, `latticeBackwardPrice`, `paperBinomCallPrice`,
  `paperSingleStepCallPrice_eq`, `log_binomUp_eq`, `log_binomDown_eq`,
  `crr_log_return_second_moment`, `geometricBrownianMotion_log_increment`,
  `paperLinearUpProb_not_mem_Icc`.
* Section *Transformation/convergence from Black-Scholes to Binomial Model*: `itmThreshold`,
  `crrTerminalStock_gt_iff`, `binomStockTail`, `binomBondTail`, `crrCallPrice_eq_sub_tails`.
* Section *Calculating implied volatility inversely via binomial model*: `paperTenLayerCallPrice`.
* Sections *Numerical Finding* and *Discussion*:
  `crrBinomCallPrice_lt_paperBinomCallPrice_zero_rate`, `monoOn_paperBinomCallPrice_zero_rate`,
  `paperImpliedVol_lt_crrImpliedVol`, and the concrete multi-layer lattice witnesses.
-/

@[expose] public section

noncomputable section

open MeasureTheory Finset
open scoped MeasureTheory ProbabilityTheory NNReal

namespace Papers.arxiv_2207_09033

/-! ### Binomial step parameters and risk-neutral probabilities -/

section StepParameters

/-- Multiplicative up-step factor `exp(σ * √dt)` over time step `dt` at volatility `σ`. -/
def binomUp (σ dt : ℝ) : ℝ :=
  Real.exp (σ * √dt)

/-- Definitional formula for `binomUp`. -/
theorem binomUp_def (σ dt : ℝ) : binomUp σ dt = Real.exp (σ * √dt) :=
  (rfl)

/-- Evaluation formula for `binomUp`. -/
@[simp, grind =]
theorem binomUp_apply (σ dt : ℝ) : binomUp σ dt = Real.exp (σ * √dt) :=
  (rfl)

/-- Positivity of `binomUp σ dt` for all `σ` and `dt`. -/
theorem binomUp_pos (σ dt : ℝ) : 0 < binomUp σ dt :=
  Real.exp_pos _

/-- Multiplicative down-step factor `exp(-σ * √dt)` over time step `dt` at volatility `σ`. -/
def binomDown (σ dt : ℝ) : ℝ :=
  Real.exp (-σ * √dt)

/-- Definitional formula for `binomDown`. -/
theorem binomDown_def (σ dt : ℝ) : binomDown σ dt = Real.exp (-σ * √dt) :=
  (rfl)

/-- Evaluation formula for `binomDown`. -/
@[simp, grind =]
theorem binomDown_apply (σ dt : ℝ) : binomDown σ dt = Real.exp (-σ * √dt) :=
  (rfl)

/-- Positivity of `binomDown σ dt` for all `σ` and `dt`. -/
theorem binomDown_pos (σ dt : ℝ) : 0 < binomDown σ dt :=
  Real.exp_pos _

/-- Reciprocal relation `binomDown σ dt = (binomUp σ dt)⁻¹`. -/
theorem binomDown_eq_inv_binomUp (σ dt : ℝ) : binomDown σ dt = (binomUp σ dt)⁻¹ := by
  rw [binomDown_apply, binomUp_apply, ← Real.exp_neg, neg_mul]

/-- Gross risk-free compounding factor `exp(r * dt)` over time step `dt` at rate `r`. -/
def binomGrossRate (r dt : ℝ) : ℝ :=
  Real.exp (r * dt)

/-- Definitional formula for `binomGrossRate`. -/
theorem binomGrossRate_def (r dt : ℝ) : binomGrossRate r dt = Real.exp (r * dt) :=
  (rfl)

/-- Evaluation formula for `binomGrossRate`. -/
@[simp, grind =]
theorem binomGrossRate_apply (r dt : ℝ) : binomGrossRate r dt = Real.exp (r * dt) :=
  (rfl)

/-- Positivity of `binomGrossRate r dt` for all `r` and `dt`. -/
theorem binomGrossRate_pos (r dt : ℝ) : 0 < binomGrossRate r dt :=
  Real.exp_pos _

/-- Exact Cox--Ross--Rubinstein risk-neutral up-move probability for step `dt`, rate `r`, and
volatility `σ`. -/
def crrUpProb (r σ dt : ℝ) : ℝ :=
  ProbabilityTheory.crrRiskNeutralProb (binomGrossRate r dt) (binomUp σ dt) (binomDown σ dt)

/-- Definitional formula for `crrUpProb`. -/
theorem crrUpProb_def (r σ dt : ℝ) :
    crrUpProb r σ dt =
      ProbabilityTheory.crrRiskNeutralProb (binomGrossRate r dt) (binomUp σ dt)
        (binomDown σ dt) :=
  (rfl)

/-- Evaluation formula for `crrUpProb`. -/
@[simp, grind =]
theorem crrUpProb_apply (r σ dt : ℝ) :
    crrUpProb r σ dt =
      ProbabilityTheory.crrRiskNeutralProb (binomGrossRate r dt) (binomUp σ dt)
        (binomDown σ dt) :=
  (rfl)

/-- First-order linearized risk-neutral up-move probability `1 / 2 + (r * √dt) / (2 * σ)`. -/
def paperLinearUpProb (r σ dt : ℝ) : ℝ :=
  1 / 2 + (r * √dt) / (2 * σ)

/-- Definitional formula for `paperLinearUpProb`. -/
theorem paperLinearUpProb_def (r σ dt : ℝ) :
    paperLinearUpProb r σ dt = 1 / 2 + (r * √dt) / (2 * σ) :=
  (rfl)

/-- Evaluation formula for `paperLinearUpProb`. -/
@[simp, grind =]
theorem paperLinearUpProb_apply (r σ dt : ℝ) :
    paperLinearUpProb r σ dt = 1 / 2 + (r * √dt) / (2 * σ) :=
  (rfl)

/-- Product of `binomUp` and `binomDown` equals `1`. -/
theorem binomUp_mul_binomDown (σ dt : ℝ) : binomUp σ dt * binomDown σ dt = 1 := by
  rw [binomUp_apply, binomDown_apply, ← Real.exp_add]
  simp

/-- Strict ordering `binomDown σ dt < binomUp σ dt` for positive `σ` and `dt`. -/
theorem binomDown_lt_binomUp {σ dt : ℝ} (hσ : 0 < σ) (hdt : 0 < dt) :
    binomDown σ dt < binomUp σ dt := by
  rw [binomDown_apply, binomUp_apply, Real.exp_lt_exp]
  have hsq : 0 < √dt := Real.sqrt_pos.mpr hdt
  nlinarith

/-- Strict no-arbitrage ordering `binomDown σ dt < binomGrossRate r dt < binomUp σ dt` whenever
`|r| * √dt < σ` and `0 < dt`. -/
theorem binomDown_lt_grossRate_lt_binomUp {r σ dt : ℝ} (hrσ : |r| * √dt < σ) (hdt : 0 < dt) :
    binomDown σ dt < binomGrossRate r dt ∧ binomGrossRate r dt < binomUp σ dt := by
  have hsq : 0 < √dt := Real.sqrt_pos.mpr hdt
  have hdt_eq : r * dt = (r * √dt) * √dt := by
    rw [mul_assoc, Real.mul_self_sqrt hdt.le]
  have hr_abs : -|r| ≤ r ∧ r ≤ |r| := ⟨neg_abs_le r, le_abs_self r⟩
  have h1 : -σ * √dt < r * dt := by
    have hdiff : r * dt - (-σ * √dt) = (r * √dt + σ) * √dt := by
      rw [hdt_eq]
      ring
    have hpos : 0 < r * √dt + σ := by nlinarith [hr_abs.1]
    linarith [mul_pos hpos hsq]
  have h2 : r * dt < σ * √dt := by
    have hdiff : σ * √dt - r * dt = (σ - r * √dt) * √dt := by
      rw [hdt_eq]
      ring
    have hpos : 0 < σ - r * √dt := by nlinarith [hr_abs.2]
    linarith [mul_pos hpos hsq]
  rw [binomDown_apply, binomGrossRate_apply, binomUp_apply, Real.exp_lt_exp, Real.exp_lt_exp]
  exact ⟨h1, h2⟩

/-- Non-degeneracy of the CRR risk-neutral probability `crrUpProb r σ dt ∈ (0, 1)` whenever
`|r| * √dt < σ` and `0 < dt`. -/
theorem crrUpProb_mem_Ioo {r σ dt : ℝ} (hrσ : |r| * √dt < σ) (hdt : 0 < dt) :
    0 < crrUpProb r σ dt ∧ crrUpProb r σ dt < 1 := by
  have hσ : 0 < σ := lt_of_le_of_lt (mul_nonneg (abs_nonneg r) (Real.sqrt_nonneg dt)) hrσ
  exact (ProbabilityTheory.crrRiskNeutralProb_mem_Ioo_iff
    (binomDown_lt_binomUp hσ hdt)).mpr (binomDown_lt_grossRate_lt_binomUp hrσ hdt)

/-- Discounted single-step martingale identity for `crrUpProb` when `0 < σ` and `0 < dt`. -/
theorem crrUpProb_martingale {r σ dt : ℝ} (hσ : 0 < σ) (hdt : 0 < dt) :
    (binomGrossRate r dt)⁻¹ *
      (crrUpProb r σ dt * binomUp σ dt + (1 - crrUpProb r σ dt) * binomDown σ dt) = 1 := by
  have hud : binomUp σ dt ≠ binomDown σ dt := (binomDown_lt_binomUp hσ hdt).ne'
  rw [crrUpProb_apply, ProbabilityTheory.crrRiskNeutralProb_mul_add hud,
    inv_mul_cancel₀ (binomGrossRate_pos r dt).ne']

/-- At zero interest rate `r = 0`, `paperLinearUpProb 0 σ dt` equals `1 / 2`. -/
theorem paperLinearUpProb_zero_rate (σ dt : ℝ) :
    paperLinearUpProb 0 σ dt = 1 / 2 := by
  simp [paperLinearUpProb_apply]

end StepParameters

/-! ### Multi-step lattice backward induction and option pricing -/

section LatticeBackwardInduction

/-- Multi-step backward lattice valuation at layer `k` and up-step state `j` on an `N`-layer
binomial tree with gross per-step return `R`, up-step probability `q`, and terminal payoff
`payoff : ℕ → ℝ`. -/
def latticeBackwardPrice (N : ℕ) (R q : ℝ) (payoff : ℕ → ℝ) (k j : ℕ) : ℝ :=
  if k < N then
    R⁻¹ * (q * latticeBackwardPrice N R q payoff (k + 1) (j + 1) +
      (1 - q) * latticeBackwardPrice N R q payoff (k + 1) j)
  else payoff j
termination_by N - k

/-- Piecewise backward recurrence for `latticeBackwardPrice`. -/
theorem latticeBackwardPrice_def (N : ℕ) (R q : ℝ) (payoff : ℕ → ℝ) (k j : ℕ) :
    latticeBackwardPrice N R q payoff k j =
      if k < N then
        R⁻¹ * (q * latticeBackwardPrice N R q payoff (k + 1) (j + 1) +
          (1 - q) * latticeBackwardPrice N R q payoff (k + 1) j)
      else payoff j := by
  rw [latticeBackwardPrice]

/-- Beyond or at horizon `N`, `latticeBackwardPrice N R q payoff k j` equals `payoff j`. -/
theorem latticeBackwardPrice_of_ge (N : ℕ) (R q : ℝ) (payoff : ℕ → ℝ) {k : ℕ}
    (hk : N ≤ k) (j : ℕ) :
    latticeBackwardPrice N R q payoff k j = payoff j := by
  rw [latticeBackwardPrice_def, ite_eq_right_of_eq_false _ _ (eq_false (not_lt.mpr hk))]

/-- At maturity layer `k = N`, `latticeBackwardPrice N R q payoff N j` equals `payoff j`. -/
@[simp, grind =]
theorem latticeBackwardPrice_self (N : ℕ) (R q : ℝ) (payoff : ℕ → ℝ) (j : ℕ) :
    latticeBackwardPrice N R q payoff N j = payoff j :=
  latticeBackwardPrice_of_ge N R q payoff le_rfl j

/-- At zero horizon `N = 0`, `latticeBackwardPrice 0 R q payoff k j` equals `payoff j`. -/
@[simp, grind =]
theorem latticeBackwardPrice_zero (R q : ℝ) (payoff : ℕ → ℝ) (k j : ℕ) :
    latticeBackwardPrice 0 R q payoff k j = payoff j :=
  latticeBackwardPrice_of_ge 0 R q payoff (Nat.zero_le k) j

/-- One-step backward induction identity for `latticeBackwardPrice` when `k < N`. -/
theorem latticeBackwardPrice_of_lt (N : ℕ) (R q : ℝ) (payoff : ℕ → ℝ) {k : ℕ}
    (hk : k < N) (j : ℕ) :
    latticeBackwardPrice N R q payoff k j =
      R⁻¹ * (q * latticeBackwardPrice N R q payoff (k + 1) (j + 1) +
        (1 - q) * latticeBackwardPrice N R q payoff (k + 1) j) := by
  rw [latticeBackwardPrice_def, ite_eq_left_of_eq_true _ _ (eq_true hk)]

/-- Exact CRR European call price over `N` steps with initial spot `S₀`, strike `K`, risk-free rate
`r`, maturity `T`, and volatility `σ`. -/
def crrBinomCallPrice (N : ℕ) (S₀ K r T σ : ℝ) : ℝ :=
  ProbabilityTheory.crrCallPrice N S₀ (binomGrossRate r (T / N))
    (binomUp σ (T / N)) (binomDown σ (T / N)) K

/-- Definitional formula for `crrBinomCallPrice`. -/
theorem crrBinomCallPrice_def (N : ℕ) (S₀ K r T σ : ℝ) :
    crrBinomCallPrice N S₀ K r T σ =
      ProbabilityTheory.crrCallPrice N S₀ (binomGrossRate r (T / N))
        (binomUp σ (T / N)) (binomDown σ (T / N)) K :=
  (rfl)

/-- Evaluation formula for `crrBinomCallPrice`. -/
@[simp, grind =]
theorem crrBinomCallPrice_apply (N : ℕ) (S₀ K r T σ : ℝ) :
    crrBinomCallPrice N S₀ K r T σ =
      ProbabilityTheory.crrCallPrice N S₀ (binomGrossRate r (T / N))
        (binomUp σ (T / N)) (binomDown σ (T / N)) K :=
  (rfl)

/-- Exact CRR European put price over `N` steps with initial spot `S₀`, strike `K`, risk-free rate
`r`, maturity `T`, and volatility `σ`. -/
def crrBinomPutPrice (N : ℕ) (S₀ K r T σ : ℝ) : ℝ :=
  ProbabilityTheory.crrPutPrice N S₀ (binomGrossRate r (T / N))
    (binomUp σ (T / N)) (binomDown σ (T / N)) K

/-- Definitional formula for `crrBinomPutPrice`. -/
theorem crrBinomPutPrice_def (N : ℕ) (S₀ K r T σ : ℝ) :
    crrBinomPutPrice N S₀ K r T σ =
      ProbabilityTheory.crrPutPrice N S₀ (binomGrossRate r (T / N))
        (binomUp σ (T / N)) (binomDown σ (T / N)) K :=
  (rfl)

/-- Evaluation formula for `crrBinomPutPrice`. -/
@[simp, grind =]
theorem crrBinomPutPrice_apply (N : ℕ) (S₀ K r T σ : ℝ) :
    crrBinomPutPrice N S₀ K r T σ =
      ProbabilityTheory.crrPutPrice N S₀ (binomGrossRate r (T / N))
        (binomUp σ (T / N)) (binomDown σ (T / N)) K :=
  (rfl)

/-- Put--call parity for `crrBinomCallPrice` and `crrBinomPutPrice` when `1 ≤ N`, `0 < T`, and
`|r| * √(T / N) < σ`. -/
theorem crrBinomCallPrice_sub_crrBinomPutPrice {N : ℕ} (hN : 1 ≤ N)
    (S₀ K : ℝ) {r T σ : ℝ} (hT : 0 < T) (hrσ : |r| * √(T / N) < σ) :
    crrBinomCallPrice N S₀ K r T σ - crrBinomPutPrice N S₀ K r T σ =
      S₀ - K * (binomGrossRate r (T / N) ^ N)⁻¹ := by
  have hdt : 0 < T / N := div_pos hT (Nat.cast_pos.mpr hN)
  obtain ⟨hdR, hRu⟩ := binomDown_lt_grossRate_lt_binomUp hrσ hdt
  exact ProbabilityTheory.crrCallPrice_sub_crrPutPrice N S₀ K (binomDown_pos σ (T / N)) hdR hRu

/-- European call price computed via backward lattice induction with the linearized up-probability
`paperLinearUpProb r σ (T / N)`. -/
def paperBinomCallPrice (N : ℕ) (S₀ K r T σ : ℝ) : ℝ :=
  latticeBackwardPrice N (binomGrossRate r (T / N)) (paperLinearUpProb r σ (T / N))
    (fun j ↦ ProbabilityTheory.callPayoff K
      (S₀ * binomUp σ (T / N) ^ j * binomDown σ (T / N) ^ (N - j))) 0 0

/-- Definitional formula for `paperBinomCallPrice`. -/
theorem paperBinomCallPrice_def (N : ℕ) (S₀ K r T σ : ℝ) :
    paperBinomCallPrice N S₀ K r T σ =
      latticeBackwardPrice N (binomGrossRate r (T / N)) (paperLinearUpProb r σ (T / N))
        (fun j ↦ ProbabilityTheory.callPayoff K
          (S₀ * binomUp σ (T / N) ^ j * binomDown σ (T / N) ^ (N - j))) 0 0 :=
  (rfl)

/-- Evaluation formula for `paperBinomCallPrice`. -/
@[simp, grind =]
theorem paperBinomCallPrice_apply (N : ℕ) (S₀ K r T σ : ℝ) :
    paperBinomCallPrice N S₀ K r T σ =
      latticeBackwardPrice N (binomGrossRate r (T / N)) (paperLinearUpProb r σ (T / N))
        (fun j ↦ ProbabilityTheory.callPayoff K
          (S₀ * binomUp σ (T / N) ^ j * binomDown σ (T / N) ^ (N - j))) 0 0 :=
  (rfl)

/-- Ten-layer lattice call option price `paperBinomCallPrice 10 S₀ K r T σ`. -/
def paperTenLayerCallPrice (S₀ K r T σ : ℝ) : ℝ :=
  paperBinomCallPrice 10 S₀ K r T σ

/-- Definitional formula for `paperTenLayerCallPrice`. -/
theorem paperTenLayerCallPrice_def (S₀ K r T σ : ℝ) :
    paperTenLayerCallPrice S₀ K r T σ = paperBinomCallPrice 10 S₀ K r T σ :=
  (rfl)

/-- Evaluation formula for `paperTenLayerCallPrice`. -/
@[simp, grind =]
theorem paperTenLayerCallPrice_apply (S₀ K r T σ : ℝ) :
    paperTenLayerCallPrice S₀ K r T σ = paperBinomCallPrice 10 S₀ K r T σ :=
  (rfl)

private lemma crrUpCount_crrBranch_of_le {N k : ℕ} (b : Bool) (ω : Fin N → Bool) :
    ProbabilityTheory.crrUpCount k (ProbabilityTheory.crrBranch k b ω) =
      ProbabilityTheory.crrUpCount k ω := by
  simp only [ProbabilityTheory.crrUpCount_def]
  congr 1
  ext j
  simp only [mem_filter, mem_univ, true_and, ProbabilityTheory.crrBranch_apply]
  constructor
  · rintro ⟨hjk, hj⟩
    have hne : j.val ≠ k := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false hne)] at hj
    exact ⟨hjk, hj⟩
  · rintro ⟨hjk, hj⟩
    have hne : j.val ≠ k := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]
    exact ⟨hjk, hj⟩

/-- Equivalence between `latticeBackwardPrice` at node `(k, crrUpCount k ω)` and the pathwise
CRR backward pricing tree `ProbabilityTheory.crrValueProcess` when
`q = ProbabilityTheory.crrRiskNeutralProb R u d` and `k ≤ N`. -/
theorem latticeBackwardPrice_eq_crrValueProcess {N : ℕ} {R u d q : ℝ}
    (hq : q = ProbabilityTheory.crrRiskNeutralProb R u d) (payoff : ℕ → ℝ)
    {k : ℕ} (hk : k ≤ N) (ω : Fin N → Bool) :
    latticeBackwardPrice N R q payoff k (ProbabilityTheory.crrUpCount k ω) =
      ProbabilityTheory.crrValueProcess R u d
        (fun ω' ↦ payoff (ProbabilityTheory.crrUpCount N ω')) k ω := by
  suffices haux : ∀ m ≤ N, ∀ ω' : Fin N → Bool,
      latticeBackwardPrice N R q payoff (N - m) (ProbabilityTheory.crrUpCount (N - m) ω') =
        ProbabilityTheory.crrValueProcess R u d
          (fun ω'' ↦ payoff (ProbabilityTheory.crrUpCount N ω'')) (N - m) ω' by
    have h := haux (N - k) (Nat.sub_le N k) ω
    rwa [Nat.sub_sub_self hk] at h
  intro m hm
  induction m with
  | zero =>
    intro ω'
    rw [Nat.sub_zero, latticeBackwardPrice_self, ProbabilityTheory.crrValueProcess_self]
  | succ r ih =>
    intro ω'
    set k' := N - (r + 1)
    have hk' : k' < N := by omega
    have hnext : N - r = k' + 1 := by omega
    have ih' := ih (by omega)
    rw [hnext] at ih'
    have hup_t : ProbabilityTheory.crrUpCount (k' + 1) (ProbabilityTheory.crrBranch k' true ω') =
        ProbabilityTheory.crrUpCount k' ω' + 1 := by
      rw [ProbabilityTheory.crrUpCount_succ_of_lt hk', ProbabilityTheory.crrBranch_apply,
        ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_left_of_eq_true _ _ (eq_true rfl),
        crrUpCount_crrBranch_of_le]
    have hup_f : ProbabilityTheory.crrUpCount (k' + 1) (ProbabilityTheory.crrBranch k' false ω') =
        ProbabilityTheory.crrUpCount k' ω' := by
      rw [ProbabilityTheory.crrUpCount_succ_of_lt hk', ProbabilityTheory.crrBranch_apply,
        ite_eq_left_of_eq_true _ _ (eq_true rfl),
        ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true), add_zero,
        crrUpCount_crrBranch_of_le]
    rw [latticeBackwardPrice_of_lt N R q payoff hk',
      ProbabilityTheory.crrValueProcess_of_lt R u d _ hk', ← hup_t, ← hup_f,
      ih' (ProbabilityTheory.crrBranch k' true ω'),
      ih' (ProbabilityTheory.crrBranch k' false ω'), hq]

private lemma binomialSum_succ (M : ℕ) (q : ℝ) (f : ℕ → ℝ) :
    ∑ j ∈ range (M + 2), ((M + 1).choose j : ℝ) * q ^ j * (1 - q) ^ (M + 1 - j) * f j =
      ∑ j ∈ range (M + 1), (M.choose j : ℝ) * q ^ j * (1 - q) ^ (M - j) *
        ((1 - q) * f j + q * f (j + 1)) := by
  have hsplit : ∀ j ∈ range M,
      ((M + 1).choose (j + 1) : ℝ) * q ^ (j + 1) * (1 - q) ^ (M + 1 - (j + 1)) * f (j + 1) =
        (M.choose (j + 1) : ℝ) * q ^ (j + 1) * (1 - q) ^ (M - j) * f (j + 1) +
        (M.choose j : ℝ) * q ^ (j + 1) * (1 - q) ^ (M - j) * f (j + 1) := by
    intro j _
    have hch : ((M + 1).choose (j + 1) : ℝ) = (M.choose j : ℝ) + (M.choose (j + 1) : ℝ) := by
      exact_mod_cast Nat.choose_succ_succ M j
    rw [show M + 1 - (j + 1) = M - j from by omega, hch]
    ring
  have hA :
      (∑ j ∈ range M, (M.choose (j + 1) : ℝ) * q ^ (j + 1) * (1 - q) ^ (M - j) * f (j + 1)) +
        (1 - q) ^ (M + 1) * f 0 =
      ∑ j ∈ range (M + 1), (M.choose j : ℝ) * q ^ j * (1 - q) ^ (M + 1 - j) * f j := by
    rw [sum_range_succ' _ M]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, Nat.sub_zero]
    congr 1
    refine sum_congr rfl fun j _ ↦ ?_
    rw [show M + 1 - (j + 1) = M - j from by omega]
  have hB :
      (∑ j ∈ range M, (M.choose j : ℝ) * q ^ (j + 1) * (1 - q) ^ (M - j) * f (j + 1)) +
        ((M + 1).choose (M + 1) : ℝ) * q ^ (M + 1) * (1 - q) ^ (M + 1 - (M + 1)) * f (M + 1) =
      ∑ j ∈ range (M + 1), (M.choose j : ℝ) * q ^ (j + 1) * (1 - q) ^ (M - j) * f (j + 1) := by
    rw [sum_range_succ _ M]
    simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one]
  have hsum_lhs :
      ∑ j ∈ range (M + 2), ((M + 1).choose j : ℝ) * q ^ j * (1 - q) ^ (M + 1 - j) * f j =
        (∑ j ∈ range (M + 1), (M.choose j : ℝ) * q ^ j * (1 - q) ^ (M + 1 - j) * f j) +
          ∑ j ∈ range (M + 1), (M.choose j : ℝ) * q ^ (j + 1) * (1 - q) ^ (M - j) * f (j + 1) := by
    rw [sum_range_succ' _ (M + 1)]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, Nat.sub_zero]
    rw [sum_range_succ _ M, sum_congr rfl hsplit, sum_add_distrib, ← hA, ← hB]
    ring
  rw [hsum_lhs, ← sum_add_distrib]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjM : j ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [show M + 1 - j = (M - j) + 1 from by omega, pow_succ', pow_succ']
  ring

private lemma latticeBackwardPrice_sub_eq_sum (N : ℕ) (R q : ℝ) (payoff : ℕ → ℝ) (m : ℕ) :
    ∀ k ≤ N, N - k = m → ∀ j : ℕ,
      latticeBackwardPrice N R q payoff k j =
        (R ^ m)⁻¹ * ∑ i ∈ range (m + 1),
          (m.choose i : ℝ) * q ^ i * (1 - q) ^ (m - i) * payoff (j + i) := by
  induction m with
  | zero =>
    intro k hk hmk j
    have hkN : k = N := by omega
    subst hkN
    simp
  | succ m ih =>
    intro k hk hmk j
    have hklt : k < N := by omega
    have hmk1 : N - (k + 1) = m := by omega
    rw [latticeBackwardPrice_of_lt N R q payoff hklt, ih (k + 1) hklt hmk1 (j + 1),
      ih (k + 1) hklt hmk1 j]
    have hRpow : (R ^ (m + 1))⁻¹ = R⁻¹ * (R ^ m)⁻¹ := by rw [pow_succ', mul_inv]
    rw [hRpow, mul_left_comm q (R ^ m)⁻¹, mul_left_comm (1 - q) (R ^ m)⁻¹, ← mul_add, ← mul_assoc]
    congr 1
    rw [binomialSum_succ m q (fun i ↦ payoff (j + i)), mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [show j + 1 + i = j + (i + 1) from by omega]
    ring

/-- Closed-form binomial expansion of `latticeBackwardPrice N R q payoff 0 0` at date `0` for all
`N : ℕ` and `R, q : ℝ`. -/
theorem latticeBackwardPrice_zero_eq_sum (N : ℕ) (R q : ℝ) (payoff : ℕ → ℝ) :
    latticeBackwardPrice N R q payoff 0 0 =
      (R ^ N)⁻¹ * ∑ j ∈ range (N + 1),
        (N.choose j : ℝ) * q ^ j * (1 - q) ^ (N - j) * payoff j := by
  have h := latticeBackwardPrice_sub_eq_sum N R q payoff N 0 (Nat.zero_le N) (Nat.sub_zero N) 0
  simpa only [zero_add] using h

/-- Equivalence between `crrBinomCallPrice` and `latticeBackwardPrice` with `crrUpProb r σ (T / N)`
when `1 ≤ N`, `0 < T`, and `|r| * √(T / N) < σ`. -/
theorem crrBinomCallPrice_eq_latticeBackwardPrice {N : ℕ} (hN : 1 ≤ N)
    {S₀ K r T σ : ℝ} (hT : 0 < T) (hrσ : |r| * √(T / N) < σ) :
    crrBinomCallPrice N S₀ K r T σ =
      latticeBackwardPrice N (binomGrossRate r (T / N)) (crrUpProb r σ (T / N))
        (fun j ↦ ProbabilityTheory.callPayoff K
          (S₀ * binomUp σ (T / N) ^ j * binomDown σ (T / N) ^ (N - j))) 0 0 := by
  have hdt : 0 < T / N := div_pos hT (Nat.cast_pos.mpr hN)
  obtain ⟨hdR, hRu⟩ := binomDown_lt_grossRate_lt_binomUp hrσ hdt
  set R := binomGrossRate r (T / N)
  set u := binomUp σ (T / N)
  set d := binomDown σ (T / N)
  let H : (Fin N → Bool) → ℝ := fun ω ↦
    ProbabilityTheory.callPayoff K (ProbabilityTheory.crrStock S₀ R u d N ω)
  have hpay_eq : (fun ω : Fin N → Bool ↦
      ProbabilityTheory.callPayoff K
        (S₀ * u ^ ProbabilityTheory.crrUpCount N ω *
          d ^ (N - ProbabilityTheory.crrUpCount N ω))) = H := by
    ext ω
    rw [← ProbabilityTheory.crrStock_eq_pow_crrUpCount S₀ R u d le_rfl ω]
  have hlat := latticeBackwardPrice_eq_crrValueProcess (N := N) (R := R) (u := u) (d := d)
    (crrUpProb_def r σ (T / N))
    (fun j ↦ ProbabilityTheory.callPayoff K (S₀ * u ^ j * d ^ (N - j)))
    (Nat.zero_le N) (fun _ ↦ false)
  rw [ProbabilityTheory.crrUpCount_zero, hpay_eq,
    ProbabilityTheory.crrValueProcess_zero_eq (binomDown_pos σ (T / N)) hdR hRu H] at hlat
  rw [crrBinomCallPrice_def, ProbabilityTheory.crrCallPrice_def]
  exact hlat.symm

/-- Exact recovery of the single-step binomial call option formula when `N = 1`, `0 ≤ T`, and
`σ ≠ 0`. -/
theorem paperSingleStepCallPrice_eq (S₀ K r T σ : ℝ) (hT : 0 ≤ T) (hσ : σ ≠ 0) :
    paperBinomCallPrice 1 S₀ K r T σ =
      Real.exp (-r * T) *
        ((1 / 2 + (r * √T) / (2 * σ)) * max (S₀ * Real.exp (σ * √T) - K) 0 +
          (1 / 2 - (r * √T) / (2 * σ)) * max (S₀ * Real.exp (-σ * √T) - K) 0) := by
  have h2σ : 2 * σ ≠ 0 := mul_ne_zero two_ne_zero hσ
  have hT_sqrt : √T * √T = T := Real.mul_self_sqrt hT
  rw [paperBinomCallPrice_apply, latticeBackwardPrice_of_lt _ _ _ _ (by omega),
    latticeBackwardPrice_self, latticeBackwardPrice_self]
  simp only [Nat.cast_one, div_one, binomGrossRate_apply, ← Real.exp_neg, neg_mul,
    paperLinearUpProb_apply, ProbabilityTheory.callPayoff_apply, binomUp_apply, binomDown_apply,
    Nat.zero_add, Nat.sub_self, Nat.sub_zero, pow_zero, pow_one, mul_one]
  congr 1
  field_simp [h2σ]
  ring

end LatticeBackwardInduction

/-! ### In-the-money threshold and two-tail binomial decomposition -/

section InTheMoneyThreshold

/-- Critical real up-move count threshold `n / 2 - log(S₀ / K) / (2 * σ * √dt)` above which a
terminal binomial stock realization exceeds the strike `K`. -/
def itmThreshold (S₀ K σ dt : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) / 2 - Real.log (S₀ / K) / (2 * σ * √dt)

/-- Definitional formula for `itmThreshold`. -/
theorem itmThreshold_def (S₀ K σ dt : ℝ) (n : ℕ) :
    itmThreshold S₀ K σ dt n = (n : ℝ) / 2 - Real.log (S₀ / K) / (2 * σ * √dt) :=
  (rfl)

/-- Evaluation formula for `itmThreshold`. -/
@[simp, grind =]
theorem itmThreshold_apply (S₀ K σ dt : ℝ) (n : ℕ) :
    itmThreshold S₀ K σ dt n = (n : ℝ) / 2 - Real.log (S₀ / K) / (2 * σ * √dt) :=
  (rfl)

private lemma terminalStock_eq_mul_exp {S₀ K : ℝ} (σ_eff : ℝ) (hS₀ : 0 < S₀) (hK : 0 < K)
    {i n : ℕ} (hin : i ≤ n) :
    S₀ * Real.exp σ_eff ^ i * Real.exp (-σ_eff) ^ (n - i) =
      K * Real.exp (Real.log (S₀ / K) + (2 * (i : ℝ) - (n : ℝ)) * σ_eff) := by
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
  have hS₀K : S₀ = K * Real.exp (Real.log (S₀ / K)) := by
    rw [Real.exp_log (div_pos hS₀ hK), mul_div_cancel₀ _ hK.ne']
  conv_lhs => rw [hS₀K]
  rw [mul_assoc K, mul_assoc K, ← Real.exp_add, ← Real.exp_add, Nat.cast_sub hin]
  congr 2
  ring

/-- Characterization of strictly in-the-money terminal binomial stock realizations: for `0 < S₀`,
`0 < K`, `0 < σ`, `0 < dt`, and `i ≤ n`, `S₀ * binomUp σ dt ^ i * binomDown σ dt ^ (n - i) > K`
if and only if `(i : ℝ) > itmThreshold S₀ K σ dt n`. -/
theorem crrTerminalStock_gt_iff {S₀ K σ dt : ℝ} (hS₀ : 0 < S₀) (hK : 0 < K)
    (hσ : 0 < σ) (hdt : 0 < dt) {i n : ℕ} (hin : i ≤ n) :
    S₀ * binomUp σ dt ^ i * binomDown σ dt ^ (n - i) > K ↔
      (i : ℝ) > itmThreshold S₀ K σ dt n := by
  have hsq : 0 < √dt := Real.sqrt_pos.mpr hdt
  have hden : 0 < 2 * σ * √dt := by positivity
  rw [binomUp_apply, binomDown_apply, show -σ * √dt = -(σ * √dt) from by ring,
    terminalStock_eq_mul_exp (σ * √dt) hS₀ hK hin, gt_iff_lt,
    lt_mul_iff_one_lt_right hK, Real.one_lt_exp_iff, ← div_pos_iff_of_pos_right hden]
  have heq : (Real.log (S₀ / K) + (2 * (i : ℝ) - (n : ℝ)) * (σ * √dt)) / (2 * σ * √dt) =
      (i : ℝ) - itmThreshold S₀ K σ dt n := by
    rw [itmThreshold_apply]
    field_simp [hσ.ne', hsq.ne']
    ring
  rw [heq, sub_pos, gt_iff_lt]

/-- Integer in-the-money threshold index `m ≤ n + 1` separating out-of-the-money (`j < m`) and
in-the-money (`m ≤ j`) terminal binomial states when `1 < u` and `d = u⁻¹`. -/
def binomItmCutoff (n : ℕ) (S₀ u K : ℝ) : ℕ :=
  let x := (n : ℝ) / 2 - Real.log (S₀ / K) / (2 * Real.log u)
  if x < 0 then 0 else Nat.min (n + 1) (Nat.floor x + 1)

/-- Definitional formula for `binomItmCutoff`. -/
theorem binomItmCutoff_def (n : ℕ) (S₀ u K : ℝ) :
    binomItmCutoff n S₀ u K =
      let x := (n : ℝ) / 2 - Real.log (S₀ / K) / (2 * Real.log u)
      if x < 0 then 0 else Nat.min (n + 1) (Nat.floor x + 1) :=
  (rfl)

/-- Evaluation formula for `binomItmCutoff`. -/
@[simp, grind =]
theorem binomItmCutoff_apply (n : ℕ) (S₀ u K : ℝ) :
    binomItmCutoff n S₀ u K =
      let x := (n : ℝ) / 2 - Real.log (S₀ / K) / (2 * Real.log u)
      if x < 0 then 0 else Nat.min (n + 1) (Nat.floor x + 1) :=
  (rfl)

/-- When the real critical index `(n : ℝ) / 2 - Real.log (S₀ / K) / (2 * Real.log u)` is
nonnegative, `binomItmCutoff n S₀ u K` equals
`Nat.min (n + 1) (Nat.floor (max 0 ((n : ℝ) / 2 - Real.log (S₀ / K) / (2 * Real.log u))) + 1)`.
-/
theorem binomItmCutoff_eq_min_floor_max {n : ℕ} {S₀ u K : ℝ}
    (hx : 0 ≤ (n : ℝ) / 2 - Real.log (S₀ / K) / (2 * Real.log u)) :
    binomItmCutoff n S₀ u K =
      Nat.min (n + 1)
        (Nat.floor (max 0 ((n : ℝ) / 2 - Real.log (S₀ / K) / (2 * Real.log u))) + 1) := by
  rw [binomItmCutoff_apply]
  dsimp only
  rw [ite_eq_right_of_eq_false _ _ (eq_false (not_lt.mpr hx)), max_eq_right hx]

/-- Stock-numéraire upper-tail binomial sum appearing in the closed-form CRR call option
decomposition. -/
def binomStockTail (n : ℕ) (S₀ R u d K : ℝ) : ℝ :=
  ∑ j ∈ Ico (binomItmCutoff n S₀ u K) (n + 1),
    (n.choose j : ℝ) * ProbabilityTheory.crrStockNumeraireProb R u d ^ j *
      (1 - ProbabilityTheory.crrStockNumeraireProb R u d) ^ (n - j)

/-- Definitional formula for `binomStockTail`. -/
theorem binomStockTail_def (n : ℕ) (S₀ R u d K : ℝ) :
    binomStockTail n S₀ R u d K =
      ∑ j ∈ Ico (binomItmCutoff n S₀ u K) (n + 1),
        (n.choose j : ℝ) * ProbabilityTheory.crrStockNumeraireProb R u d ^ j *
          (1 - ProbabilityTheory.crrStockNumeraireProb R u d) ^ (n - j) :=
  (rfl)

/-- Evaluation formula for `binomStockTail`. -/
@[simp, grind =]
theorem binomStockTail_apply (n : ℕ) (S₀ R u d K : ℝ) :
    binomStockTail n S₀ R u d K =
      ∑ j ∈ Ico (binomItmCutoff n S₀ u K) (n + 1),
        (n.choose j : ℝ) * ProbabilityTheory.crrStockNumeraireProb R u d ^ j *
          (1 - ProbabilityTheory.crrStockNumeraireProb R u d) ^ (n - j) :=
  (rfl)

/-- Risk-neutral bond-numéraire upper-tail binomial sum appearing in the closed-form CRR call
option decomposition. -/
def binomBondTail (n : ℕ) (S₀ R u d K : ℝ) : ℝ :=
  ∑ j ∈ Ico (binomItmCutoff n S₀ u K) (n + 1),
    (n.choose j : ℝ) * ProbabilityTheory.crrRiskNeutralProb R u d ^ j *
      (1 - ProbabilityTheory.crrRiskNeutralProb R u d) ^ (n - j)

/-- Definitional formula for `binomBondTail`. -/
theorem binomBondTail_def (n : ℕ) (S₀ R u d K : ℝ) :
    binomBondTail n S₀ R u d K =
      ∑ j ∈ Ico (binomItmCutoff n S₀ u K) (n + 1),
        (n.choose j : ℝ) * ProbabilityTheory.crrRiskNeutralProb R u d ^ j *
          (1 - ProbabilityTheory.crrRiskNeutralProb R u d) ^ (n - j) :=
  (rfl)

/-- Evaluation formula for `binomBondTail`. -/
@[simp, grind =]
theorem binomBondTail_apply (n : ℕ) (S₀ R u d K : ℝ) :
    binomBondTail n S₀ R u d K =
      ∑ j ∈ Ico (binomItmCutoff n S₀ u K) (n + 1),
        (n.choose j : ℝ) * ProbabilityTheory.crrRiskNeutralProb R u d ^ j *
          (1 - ProbabilityTheory.crrRiskNeutralProb R u d) ^ (n - j) :=
  (rfl)

/-- Closed-form two-tail decomposition of `ProbabilityTheory.crrCallPrice` into
`S₀ * binomStockTail - K * (R ^ n)⁻¹ * binomBondTail` when `0 < S₀`, `0 < K`, `0 < d < R < u`,
`1 < u`, and `d = u⁻¹`. -/
theorem crrCallPrice_eq_sub_tails (n : ℕ) (S₀ : ℝ) {R u d : ℝ} (K : ℝ)
    (hS₀ : 0 < S₀) (hK : 0 < K) (hd : 0 < d) (hdR : d < R) (hRu : R < u)
    (hu : 1 < u) (hdu : d = u⁻¹) :
    ProbabilityTheory.crrCallPrice n S₀ R u d K =
      S₀ * binomStockTail n S₀ R u d K -
        K * (R ^ n)⁻¹ * binomBondTail n S₀ R u d K := by
  have hlu : 0 < Real.log u := Real.log_pos hu
  have hu_pos : 0 < u := lt_trans zero_lt_one hu
  set x : ℝ := (n : ℝ) / 2 - Real.log (S₀ / K) / (2 * Real.log u)
  set m : ℕ := binomItmCutoff n S₀ u K
  have hm : m ≤ n + 1 := by
    dsimp only [m]; rw [binomItmCutoff_apply]; dsimp only
    split_ifs
    · exact Nat.zero_le _
    · exact Nat.min_le_left _ _
  have hstock_eq : ∀ j ≤ n,
      S₀ * u ^ j * d ^ (n - j) =
        K * Real.exp (2 * Real.log u * ((j : ℝ) - x)) := fun j hjn ↦ by
    have hu_exp : u = Real.exp (Real.log u) := (Real.exp_log hu_pos).symm
    have hd_exp : d = Real.exp (-Real.log u) := by
      rw [hdu, Real.exp_neg, Real.exp_log hu_pos]
    have hx_eq : x = (n : ℝ) / 2 - Real.log (S₀ / K) / (2 * Real.log u) := rfl
    rw [hu_exp, hd_exp, terminalStock_eq_mul_exp (Real.log u) hS₀ hK hjn, Real.log_exp, hx_eq]
    congr 2; field_simp [hlu.ne']; ring
  have hsplit : ∀ j ≤ n,
      (m ≤ j → K ≤ S₀ * u ^ j * d ^ (n - j)) ∧
      (j < m → S₀ * u ^ j * d ^ (n - j) ≤ K) := by
    intro j hjn; rw [hstock_eq j hjn]; constructor
    · intro hmj
      have hxle : x ≤ (j : ℝ) := by
        dsimp only [m] at hmj; rw [binomItmCutoff_apply] at hmj; dsimp only at hmj
        split_ifs at hmj with hx
        · change x < 0 at hx; linarith [Nat.cast_nonneg (α := ℝ) j]
        · change min (n + 1) (Nat.floor x + 1) ≤ j at hmj
          rcases le_total (n + 1) (Nat.floor x + 1) with hmin | hmin
          · rw [min_eq_left hmin] at hmj; omega
          · rw [min_eq_right hmin] at hmj
            have h1 : x < (Nat.floor x : ℝ) + 1 := Nat.lt_floor_add_one x
            have h2 : ((Nat.floor x + 1 : ℕ) : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hmj
            push_cast at h2; linarith
      have hexp : 1 ≤ Real.exp (2 * Real.log u * ((j : ℝ) - x)) :=
        Real.one_le_exp (mul_nonneg (by positivity) (sub_nonneg.mpr hxle))
      simpa using mul_le_mul_of_nonneg_left hexp hK.le
    · intro hjm
      have hlex : (j : ℝ) ≤ x := by
        dsimp only [m] at hjm; rw [binomItmCutoff_apply] at hjm; dsimp only at hjm
        split_ifs at hjm with hx
        · omega
        · have hx0 : 0 ≤ x := not_lt.mp hx
          change j < min (n + 1) (Nat.floor x + 1) at hjm
          have hlt : j < Nat.floor x + 1 := lt_of_lt_of_le hjm (min_le_right _ _)
          have hle : j ≤ Nat.floor x := by omega
          exact (Nat.cast_le.mpr hle).trans (Nat.floor_le hx0)
      have hexp : Real.exp (2 * Real.log u * ((j : ℝ) - x)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (sub_nonpos.mpr hlex))
      simpa using mul_le_mul_of_nonneg_left hexp hK.le
  rw [binomStockTail_apply, binomBondTail_apply]
  exact ProbabilityTheory.crrCallPrice_eq_sub_binomial_tails n S₀ K hd hdR hRu hm hsplit

/-- Two-tail decomposition specialized to `crrBinomCallPrice` when `1 ≤ N`, `0 < S₀`, `0 < K`,
`0 < T`, and `|r| * √(T / N) < σ`. -/
theorem crrBinomCallPrice_eq_sub_tails {N : ℕ} (hN : 1 ≤ N) {S₀ K r T σ : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hT : 0 < T) (hrσ : |r| * √(T / N) < σ) :
    crrBinomCallPrice N S₀ K r T σ =
      S₀ * binomStockTail N S₀ (binomGrossRate r (T / N))
          (binomUp σ (T / N)) (binomDown σ (T / N)) K -
        K * (binomGrossRate r (T / N) ^ N)⁻¹ *
          binomBondTail N S₀ (binomGrossRate r (T / N))
            (binomUp σ (T / N)) (binomDown σ (T / N)) K := by
  have hdt : 0 < T / N := div_pos hT (Nat.cast_pos.mpr hN)
  have hσ : 0 < σ := lt_of_le_of_lt (mul_nonneg (abs_nonneg r) (Real.sqrt_nonneg _)) hrσ
  obtain ⟨hdR, hRu⟩ := binomDown_lt_grossRate_lt_binomUp hrσ hdt
  have hu : 1 < binomUp σ (T / N) := by
    rw [binomUp_apply, Real.one_lt_exp_iff]
    exact mul_pos hσ (Real.sqrt_pos.mpr hdt)
  exact crrCallPrice_eq_sub_tails N S₀ K hS₀ hK (binomDown_pos σ (T / N)) hdR hRu hu
    (binomDown_eq_inv_binomUp σ (T / N))

end InTheMoneyThreshold

/-! ### Volatility reflection symmetry and zero-rate underestimation -/

section SymmetryAndUnderestimation

/-- Volatility reflection `σ ↦ -σ` swaps `binomUp` with `binomDown`. -/
theorem binomUp_neg (σ dt : ℝ) : binomUp (-σ) dt = binomDown σ dt := by
  simp [binomUp_apply, binomDown_apply]

/-- Volatility reflection `σ ↦ -σ` swaps `binomDown` with `binomUp`. -/
theorem binomDown_neg (σ dt : ℝ) : binomDown (-σ) dt = binomUp σ dt := by
  simp [binomUp_apply, binomDown_apply]

/-- Volatility reflection `σ ↦ -σ` sends `crrUpProb r σ dt` to `1 - crrUpProb r σ dt` whenever
`σ ≠ 0` and `0 < dt`. -/
theorem crrUpProb_neg (r : ℝ) {σ : ℝ} (hσ : σ ≠ 0) {dt : ℝ} (hdt : 0 < dt) :
    crrUpProb r (-σ) dt = 1 - crrUpProb r σ dt := by
  have hsq : √dt ≠ 0 := (Real.sqrt_pos.mpr hdt).ne'
  have hud : binomUp σ dt ≠ binomDown σ dt := by
    rw [binomUp_apply, binomDown_apply, ne_eq, Real.exp_eq_exp]
    intro h; apply hσ
    have h2 : 2 * σ * √dt = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h2σ | hsq0
    · linarith
    · exact absurd hsq0 hsq
  rw [crrUpProb_apply, crrUpProb_apply, binomUp_neg, binomDown_neg,
    ProbabilityTheory.crrRiskNeutralProb_def, ProbabilityTheory.crrRiskNeutralProb_def]
  have hne : binomUp σ dt - binomDown σ dt ≠ 0 := sub_ne_zero.mpr hud
  have hne' : binomDown σ dt - binomUp σ dt ≠ 0 := sub_ne_zero.mpr hud.symm
  field_simp [hne, hne']; ring

/-- Volatility reflection `σ ↦ -σ` sends `paperLinearUpProb r σ dt` to
`1 - paperLinearUpProb r σ dt`. -/
theorem paperLinearUpProb_neg (r σ dt : ℝ) :
    paperLinearUpProb r (-σ) dt = 1 - paperLinearUpProb r σ dt := by
  rw [paperLinearUpProb_apply, paperLinearUpProb_apply]; ring

private def flipPath (N : ℕ) : (Fin N → Bool) ≃ (Fin N → Bool) where
  toFun ω i := !ω i
  invFun ω i := !ω i
  left_inv ω := funext fun i ↦ Bool.not_not (ω i)
  right_inv ω := funext fun i ↦ Bool.not_not (ω i)

private lemma crrUpCount_flipPath (N : ℕ) (ω : Fin N → Bool) :
    ProbabilityTheory.crrUpCount N (flipPath N ω) = N - ProbabilityTheory.crrUpCount N ω := by
  have hpart : (univ : Finset (Fin N)) =
      (univ.filter fun j : Fin N ↦ j.val < N ∧ !ω j = true) ∪
        (univ.filter fun j : Fin N ↦ j.val < N ∧ ω j = true) := by
    ext j; simp only [mem_union, mem_filter, mem_univ, j.isLt, true_and]; cases ω j <;> simp
  have hdisj : Disjoint (univ.filter fun j : Fin N ↦ j.val < N ∧ !ω j = true)
      (univ.filter fun j : Fin N ↦ j.val < N ∧ ω j = true) := by
    rw [disjoint_filter]; intro j _ h1 h2; rw [h2.2] at h1; exact Bool.noConfusion h1.2
  have hcard : (univ.filter fun j : Fin N ↦ j.val < N ∧ !ω j = true).card +
      (univ.filter fun j : Fin N ↦ j.val < N ∧ ω j = true).card = N := by
    rw [← card_union_of_disjoint hdisj, ← hpart, card_fin]
  have h1 : ProbabilityTheory.crrUpCount N (flipPath N ω) =
      (univ.filter fun j : Fin N ↦ j.val < N ∧ !ω j = true).card := by
    rw [ProbabilityTheory.crrUpCount_def]; rfl
  have h2 : ProbabilityTheory.crrUpCount N ω =
      (univ.filter fun j : Fin N ↦ j.val < N ∧ ω j = true).card := by
    rw [ProbabilityTheory.crrUpCount_def]
  omega

/-- Evenness of `crrBinomCallPrice` under volatility reflection `σ ↦ -σ` for `σ ≠ 0`. -/
theorem crrBinomCallPrice_neg (N : ℕ) (S₀ K r T : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    crrBinomCallPrice N S₀ K r T (-σ) = crrBinomCallPrice N S₀ K r T σ := by
  by_cases hdt : 0 < T / N
  · have hq : crrUpProb r (-σ) (T / N) = 1 - crrUpProb r σ (T / N) := crrUpProb_neg r hσ hdt
    rw [crrBinomCallPrice_def, crrBinomCallPrice_def,
      ProbabilityTheory.crrCallPrice_def, ProbabilityTheory.crrCallPrice_def]
    congr 1
    set R := binomGrossRate r (T / N)
    set u := binomUp σ (T / N)
    set d := binomDown σ (T / N)
    set q := crrUpProb r σ (T / N)
    have hq' : ProbabilityTheory.crrRiskNeutralProb R (binomUp (-σ) (T / N))
        (binomDown (-σ) (T / N)) = 1 - q := hq
    have hq0 : ProbabilityTheory.crrRiskNeutralProb R u d = q := rfl
    rw [hq', hq0]
    let _ : IsFiniteMeasure (ProbabilityTheory.crrMeasure N (1 - q)) := by
      rw [ProbabilityTheory.crrMeasure_def]; infer_instance
    let _ : IsFiniteMeasure (ProbabilityTheory.crrMeasure N q) := by
      rw [ProbabilityTheory.crrMeasure_def]; infer_instance
    rw [integral_fintype (hf := Integrable.of_finite),
      integral_fintype (hf := Integrable.of_finite)]
    refine (Fintype.sum_equiv (flipPath N) _ _ fun ω ↦ ?_).symm
    simp only [Measure.real, smul_eq_mul, ProbabilityTheory.crrMeasure_def,
      ProbabilityTheory.finiteWeightMeasure_singleton]
    have hwt : ProbabilityTheory.crrPathWeight (1 - q) (flipPath N ω) =
        ProbabilityTheory.crrPathWeight q ω := by
      rw [ProbabilityTheory.crrPathWeight_def, ProbabilityTheory.crrPathWeight_def,
        crrUpCount_flipPath]
      have hle : ProbabilityTheory.crrUpCount N ω ≤ N := ProbabilityTheory.crrUpCount_le le_rfl ω
      have hsub : N - (N - ProbabilityTheory.crrUpCount N ω) = ProbabilityTheory.crrUpCount N ω :=
        by omega
      have h1q : 1 - (1 - q) = q := by ring
      rw [hsub, h1q, mul_comm]
    have hstk : ProbabilityTheory.crrStock S₀ R (binomUp (-σ) (T / N))
        (binomDown (-σ) (T / N)) N (flipPath N ω) =
        ProbabilityTheory.crrStock S₀ R u d N ω := by
      rw [ProbabilityTheory.crrStock_eq_pow_crrUpCount S₀ R _ _ le_rfl (flipPath N ω),
        ProbabilityTheory.crrStock_eq_pow_crrUpCount S₀ R u d le_rfl ω,
        crrUpCount_flipPath, binomUp_neg, binomDown_neg]
      have hle : ProbabilityTheory.crrUpCount N ω ≤ N := ProbabilityTheory.crrUpCount_le le_rfl ω
      have hsub : N - (N - ProbabilityTheory.crrUpCount N ω) = ProbabilityTheory.crrUpCount N ω :=
        by omega
      rw [hsub]; ring
    rw [hwt, hstk]
  · have hsq : √(T / N) = 0 := Real.sqrt_eq_zero_of_nonpos (not_lt.mp hdt)
    have hu : binomUp (-σ) (T / N) = binomUp σ (T / N) := by simp [binomUp_apply, hsq]
    have hd : binomDown (-σ) (T / N) = binomDown σ (T / N) := by simp [binomDown_apply, hsq]
    rw [crrBinomCallPrice_def, crrBinomCallPrice_def, hu, hd]

/-- Evenness of `paperBinomCallPrice` under volatility reflection `σ ↦ -σ` for all `σ : ℝ`. -/
theorem paperBinomCallPrice_neg (N : ℕ) (S₀ K r T σ : ℝ) :
    paperBinomCallPrice N S₀ K r T (-σ) = paperBinomCallPrice N S₀ K r T σ := by
  rw [paperBinomCallPrice_def, paperBinomCallPrice_def,
    latticeBackwardPrice_zero_eq_sum, latticeBackwardPrice_zero_eq_sum]
  congr 1
  rw [← sum_range_reflect (fun j ↦ (N.choose j : ℝ) * paperLinearUpProb r σ (T / N) ^ j *
    (1 - paperLinearUpProb r σ (T / N)) ^ (N - j) *
      ProbabilityTheory.callPayoff K
        (S₀ * binomUp σ (T / N) ^ j * binomDown σ (T / N) ^ (N - j))) (N + 1)]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjN : j ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hsub1 : N + 1 - 1 - j = N - j := by omega
  have hsub2 : N - (N - j) = j := by omega
  have hch : (N.choose j : ℝ) = (N.choose (N - j) : ℝ) := by
    exact_mod_cast (Nat.choose_symm hjN).symm
  rw [hsub1, hsub2, hch, paperLinearUpProb_neg, binomUp_neg, binomDown_neg]
  have h1p : 1 - (1 - paperLinearUpProb r σ (T / N)) = paperLinearUpProb r σ (T / N) := by ring
  have hs : S₀ * binomDown σ (T / N) ^ j * binomUp σ (T / N) ^ (N - j) =
      S₀ * binomUp σ (T / N) ^ (N - j) * binomDown σ (T / N) ^ j := by ring
  rw [h1p, hs]
  ring

/-- First-order stochastic dominance of binomial expectations: if `payoff` is nondecreasing on
`{0, ..., N}` and `0 ≤ q₁ ≤ q₂ ≤ 1`, then the `Binomial(N, q₁)` expectation of `payoff` is at
most its `Binomial(N, q₂)` expectation. -/
theorem binomialSum_mono_prob {N : ℕ} {payoff : ℕ → ℝ}
    (hmono : ∀ j < N, payoff j ≤ payoff (j + 1))
    {q₁ q₂ : ℝ} (hq₁ : 0 ≤ q₁) (hq₁₂ : q₁ ≤ q₂) (hq₂ : q₂ ≤ 1) :
    ∑ j ∈ range (N + 1), (N.choose j : ℝ) * q₁ ^ j * (1 - q₁) ^ (N - j) * payoff j ≤
      ∑ j ∈ range (N + 1), (N.choose j : ℝ) * q₂ ^ j * (1 - q₂) ^ (N - j) * payoff j := by
  induction N generalizing payoff with
  | zero => simp
  | succ M ih =>
    rw [binomialSum_succ, binomialSum_succ]
    let g₂ : ℕ → ℝ := fun j ↦ (1 - q₂) * payoff j + q₂ * payoff (j + 1)
    have hstep1 :
        ∑ j ∈ range (M + 1), (M.choose j : ℝ) * q₁ ^ j * (1 - q₁) ^ (M - j) *
          ((1 - q₁) * payoff j + q₁ * payoff (j + 1)) ≤
        ∑ j ∈ range (M + 1), (M.choose j : ℝ) * q₁ ^ j * (1 - q₁) ^ (M - j) * g₂ j := by
      refine sum_le_sum fun j hj ↦ ?_
      have hjM : j < M + 1 := mem_range.mp hj
      have hwt : 0 ≤ (M.choose j : ℝ) * q₁ ^ j * (1 - q₁) ^ (M - j) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq₁ _))
          (pow_nonneg (sub_nonneg.mpr (hq₁₂.trans hq₂)) _)
      refine mul_le_mul_of_nonneg_left ?_ hwt
      have hdiff : g₂ j - ((1 - q₁) * payoff j + q₁ * payoff (j + 1)) =
          (q₂ - q₁) * (payoff (j + 1) - payoff j) := by
        simp only [g₂]
        ring
      have hpos : 0 ≤ (q₂ - q₁) * (payoff (j + 1) - payoff j) :=
        mul_nonneg (sub_nonneg.mpr hq₁₂) (sub_nonneg.mpr (hmono j hjM))
      linarith
    have hg₂_mono : ∀ j < M, g₂ j ≤ g₂ (j + 1) := by
      intro j hj
      have h1 : payoff j ≤ payoff (j + 1) := hmono j (by omega)
      have h2 : payoff (j + 1) ≤ payoff (j + 2) := hmono (j + 1) (by omega)
      simp only [g₂]
      nlinarith [sub_nonneg.mpr hq₂]
    exact hstep1.trans (ih hg₂_mono)

/-- Strict first-order stochastic dominance of binomial expectations: if `payoff` is nondecreasing
on `{0, ..., N}`, `payoff 0 < payoff N`, and `0 < q₁ < q₂ < 1`, then the `Binomial(N, q₁)`
expectation of `payoff` is strictly less than its `Binomial(N, q₂)` expectation. -/
theorem binomialSum_strictMono_prob {N : ℕ} {payoff : ℕ → ℝ}
    (hmono : ∀ j < N, payoff j ≤ payoff (j + 1)) (hstrict : payoff 0 < payoff N)
    {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq₁₂ : q₁ < q₂) (hq₂ : q₂ < 1) :
    ∑ j ∈ range (N + 1), (N.choose j : ℝ) * q₁ ^ j * (1 - q₁) ^ (N - j) * payoff j <
      ∑ j ∈ range (N + 1), (N.choose j : ℝ) * q₂ ^ j * (1 - q₂) ^ (N - j) * payoff j := by
  cases N with
  | zero => exact absurd hstrict (lt_irrefl _)
  | succ M =>
    rw [binomialSum_succ, binomialSum_succ]
    let g₂ : ℕ → ℝ := fun j ↦ (1 - q₂) * payoff j + q₂ * payoff (j + 1)
    have hex : ∃ j ∈ range (M + 1), payoff j < payoff (j + 1) := by
      by_contra hno
      push Not at hno
      have hle : ∑ j ∈ range (M + 1), (payoff (j + 1) - payoff j) ≤ 0 :=
        sum_nonpos fun j hj ↦ sub_nonpos.mpr (hno j hj)
      rw [sum_range_sub payoff (M + 1)] at hle
      linarith
    obtain ⟨j₀, hj₀, hj₀_lt⟩ := hex
    have hstep1 :
        ∑ j ∈ range (M + 1), (M.choose j : ℝ) * q₁ ^ j * (1 - q₁) ^ (M - j) *
          ((1 - q₁) * payoff j + q₁ * payoff (j + 1)) <
        ∑ j ∈ range (M + 1), (M.choose j : ℝ) * q₁ ^ j * (1 - q₁) ^ (M - j) * g₂ j := by
      refine sum_lt_sum (fun j hj ↦ ?_) ⟨j₀, hj₀, ?_⟩
      · have hjM : j < M + 1 := mem_range.mp hj
        have hwt : 0 ≤ (M.choose j : ℝ) * q₁ ^ j * (1 - q₁) ^ (M - j) :=
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq₁.le _))
            (pow_nonneg (sub_nonneg.mpr (hq₁₂.trans hq₂).le) _)
        refine mul_le_mul_of_nonneg_left ?_ hwt
        have hdiff : g₂ j - ((1 - q₁) * payoff j + q₁ * payoff (j + 1)) =
            (q₂ - q₁) * (payoff (j + 1) - payoff j) := by
          simp only [g₂]
          ring
        have hpos : 0 ≤ (q₂ - q₁) * (payoff (j + 1) - payoff j) :=
          mul_nonneg (sub_nonneg.mpr hq₁₂.le) (sub_nonneg.mpr (hmono j hjM))
        linarith
      · have hj₀M : j₀ ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hj₀)
        have hch_pos : (0 : ℝ) < M.choose j₀ := Nat.cast_pos.mpr (Nat.choose_pos hj₀M)
        have hwt_pos : 0 < (M.choose j₀ : ℝ) * q₁ ^ j₀ * (1 - q₁) ^ (M - j₀) :=
          mul_pos (mul_pos hch_pos (pow_pos hq₁ _))
            (pow_pos (sub_pos.mpr (hq₁₂.trans hq₂)) _)
        refine mul_lt_mul_of_pos_left ?_ hwt_pos
        have hdiff : g₂ j₀ - ((1 - q₁) * payoff j₀ + q₁ * payoff (j₀ + 1)) =
            (q₂ - q₁) * (payoff (j₀ + 1) - payoff j₀) := by
          simp only [g₂]
          ring
        have hpos : 0 < (q₂ - q₁) * (payoff (j₀ + 1) - payoff j₀) :=
          mul_pos (sub_pos.mpr hq₁₂) (sub_pos.mpr hj₀_lt)
        linarith
    have hg₂_mono : ∀ j < M, g₂ j ≤ g₂ (j + 1) := by
      intro j hj
      have h1 : payoff j ≤ payoff (j + 1) := hmono j (by omega)
      have h2 : payoff (j + 1) ≤ payoff (j + 2) := hmono (j + 1) (by omega)
      simp only [g₂]
      nlinarith [sub_nonneg.mpr hq₂.le]
    exact hstep1.trans_le (binomialSum_mono_prob hg₂_mono hq₁.le hq₁₂.le hq₂.le)

private lemma crrUpProb_zero_rate_lt_half {σ dt : ℝ} (hσ : 0 < σ) (hdt : 0 < dt) :
    0 < crrUpProb 0 σ dt ∧ crrUpProb 0 σ dt < 1 / 2 := by
  have hu : 1 < binomUp σ dt := by
    rw [binomUp_apply, Real.one_lt_exp_iff]
    exact mul_pos hσ (Real.sqrt_pos.mpr hdt)
  have hd : binomDown σ dt = (binomUp σ dt)⁻¹ := binomDown_eq_inv_binomUp σ dt
  have hR : binomGrossRate 0 dt = 1 := by simp [binomGrossRate_apply]
  rw [crrUpProb_apply, hR, hd, ProbabilityTheory.crrRiskNeutralProb_def]
  set u := binomUp σ dt
  have hu0 : u ≠ 0 := (lt_trans zero_lt_one hu).ne'
  have hu1 : u - 1 ≠ 0 := sub_ne_zero.mpr hu.ne'
  have hu2 : u ^ 2 - 1 ≠ 0 := by nlinarith
  have heq : (1 - u⁻¹) / (u - u⁻¹) = 1 / (u + 1) := by
    field_simp [hu0, hu1, hu2]
    ring
  rw [heq]
  refine ⟨by positivity, ?_⟩
  rw [one_div, one_div]
  exact inv_strictAnti₀ (by positivity) (by linarith)

private lemma terminalCallPayoff_mono {S₀ u d : ℝ} (hS₀ : 0 < S₀) (hu : 0 < u) (hd : 0 < d)
    (hdu : d ≤ u) (K : ℝ) (N : ℕ) :
    ∀ j < N,
      ProbabilityTheory.callPayoff K (S₀ * u ^ j * d ^ (N - j)) ≤
        ProbabilityTheory.callPayoff K (S₀ * u ^ (j + 1) * d ^ (N - (j + 1))) := by
  intro j hj
  rw [ProbabilityTheory.callPayoff_apply, ProbabilityTheory.callPayoff_apply]
  refine max_le_max_right 0 (sub_le_sub_right ?_ K)
  have hsub : N - j = (N - (j + 1)) + 1 := by omega
  rw [hsub, pow_succ, pow_succ]
  have hbase : 0 ≤ S₀ * u ^ j * d ^ (N - (j + 1)) := by positivity
  calc S₀ * u ^ j * (d ^ (N - (j + 1)) * d)
      = (S₀ * u ^ j * d ^ (N - (j + 1))) * d := by ring
    _ ≤ (S₀ * u ^ j * d ^ (N - (j + 1))) * u := mul_le_mul_of_nonneg_left hdu hbase
    _ = S₀ * (u ^ j * u) * d ^ (N - (j + 1)) := by ring

/-- At zero risk-free rate `r = 0`, the exact CRR call price `crrBinomCallPrice N S₀ K 0 T σ`
never exceeds the paper's linearized-probability lattice call price
`paperBinomCallPrice N S₀ K 0 T σ`. -/
theorem crrBinomCallPrice_le_paperBinomCallPrice_zero_rate {N : ℕ} (hN : 1 ≤ N)
    {S₀ K T σ : ℝ} (hS₀ : 0 < S₀) (hT : 0 < T) (hσ : 0 < σ) :
    crrBinomCallPrice N S₀ K 0 T σ ≤ paperBinomCallPrice N S₀ K 0 T σ := by
  have hdt : 0 < T / N := div_pos hT (Nat.cast_pos.mpr hN)
  have hrσ : |(0 : ℝ)| * √(T / N) < σ := by simpa using hσ
  rw [crrBinomCallPrice_eq_latticeBackwardPrice hN hT hrσ,
    latticeBackwardPrice_zero_eq_sum, paperBinomCallPrice_def,
    latticeBackwardPrice_zero_eq_sum]
  have hR : binomGrossRate 0 (T / N) = 1 := by simp [binomGrossRate_apply]
  rw [hR, one_pow, inv_one, one_mul, one_mul, paperLinearUpProb_zero_rate]
  obtain ⟨hq0, hq1⟩ := crrUpProb_zero_rate_lt_half hσ hdt
  have hmono := terminalCallPayoff_mono hS₀ (binomUp_pos σ (T / N))
    (binomDown_pos σ (T / N)) (binomDown_lt_binomUp hσ hdt).le K N
  exact binomialSum_mono_prob hmono hq0.le hq1.le (by norm_num)

/-- Strict zero-rate call price underestimation: when `r = 0` and the strike `K` lies strictly
between the lowest and highest terminal binomial stock prices
(`S₀ * binomDown σ (T / N) ^ N < K < S₀ * binomUp σ (T / N) ^ N`), the exact CRR call price is
strictly smaller than `paperBinomCallPrice N S₀ K 0 T σ`. -/
theorem crrBinomCallPrice_lt_paperBinomCallPrice_zero_rate {N : ℕ} (hN : 1 ≤ N)
    {S₀ K T σ : ℝ} (hS₀ : 0 < S₀) (hT : 0 < T) (hσ : 0 < σ)
    (hlow : S₀ * binomDown σ (T / N) ^ N < K) (hhigh : K < S₀ * binomUp σ (T / N) ^ N) :
    crrBinomCallPrice N S₀ K 0 T σ < paperBinomCallPrice N S₀ K 0 T σ := by
  have hdt : 0 < T / N := div_pos hT (Nat.cast_pos.mpr hN)
  have hrσ : |(0 : ℝ)| * √(T / N) < σ := by simpa using hσ
  rw [crrBinomCallPrice_eq_latticeBackwardPrice hN hT hrσ,
    latticeBackwardPrice_zero_eq_sum, paperBinomCallPrice_def,
    latticeBackwardPrice_zero_eq_sum]
  have hR : binomGrossRate 0 (T / N) = 1 := by simp [binomGrossRate_apply]
  rw [hR, one_pow, inv_one, one_mul, one_mul, paperLinearUpProb_zero_rate]
  obtain ⟨hq0, hq1⟩ := crrUpProb_zero_rate_lt_half hσ hdt
  have hmono := terminalCallPayoff_mono hS₀ (binomUp_pos σ (T / N))
    (binomDown_pos σ (T / N)) (binomDown_lt_binomUp hσ hdt).le K N
  have hstrict : ProbabilityTheory.callPayoff K
      (S₀ * binomUp σ (T / N) ^ 0 * binomDown σ (T / N) ^ (N - 0)) <
      ProbabilityTheory.callPayoff K
        (S₀ * binomUp σ (T / N) ^ N * binomDown σ (T / N) ^ (N - N)) := by
    simp only [pow_zero, mul_one, Nat.sub_zero, Nat.sub_self]
    rw [ProbabilityTheory.callPayoff_of_le hlow.le,
      ProbabilityTheory.callPayoff_of_ge hhigh.le]
    exact sub_pos.mpr hhigh
  exact binomialSum_strictMono_prob hmono hstrict hq0 hq1 (by norm_num)

private lemma symmCallPayoff_mono {S₀ : ℝ} (hS₀ : 0 < S₀) (K : ℝ) {x₁ x₂ : ℝ}
    (hx₁ : 1 ≤ x₁) (hx₁₂ : x₁ ≤ x₂) :
    ProbabilityTheory.callPayoff K (S₀ * x₁) + ProbabilityTheory.callPayoff K (S₀ * x₁⁻¹) ≤
      ProbabilityTheory.callPayoff K (S₀ * x₂) + ProbabilityTheory.callPayoff K (S₀ * x₂⁻¹) := by
  have hx₁_pos : 0 < x₁ := lt_of_lt_of_le zero_lt_one hx₁
  have hx₂_pos : 0 < x₂ := lt_of_lt_of_le hx₁_pos hx₁₂
  have hinv_le : x₁⁻¹ ≤ x₁ := (inv_le_one_of_one_le₀ hx₁).trans hx₁
  have hS_le : S₀ * x₁⁻¹ ≤ S₀ * x₁ := mul_le_mul_of_nonneg_left hinv_le hS₀.le
  rcases le_total (S₀ * x₁) K with hK1 | hK1
  · have hK1' : S₀ * x₁⁻¹ ≤ K := hS_le.trans hK1
    rw [ProbabilityTheory.callPayoff_of_le hK1, ProbabilityTheory.callPayoff_of_le hK1', zero_add]
    exact add_nonneg (ProbabilityTheory.callPayoff_nonneg _ _)
      (ProbabilityTheory.callPayoff_nonneg _ _)
  · rcases le_total (S₀ * x₁⁻¹) K with hK2 | hK2
    · rw [ProbabilityTheory.callPayoff_of_le hK2, add_zero,
        ProbabilityTheory.callPayoff_of_ge hK1]
      have h1 : S₀ * x₁ - K ≤ ProbabilityTheory.callPayoff K (S₀ * x₂) :=
        (sub_le_sub_right (mul_le_mul_of_nonneg_left hx₁₂ hS₀.le) K).trans
          (ProbabilityTheory.sub_le_callPayoff K (S₀ * x₂))
      linarith [ProbabilityTheory.callPayoff_nonneg K (S₀ * x₂⁻¹)]
    · rw [ProbabilityTheory.callPayoff_of_ge hK1, ProbabilityTheory.callPayoff_of_ge hK2]
      have h2 := ProbabilityTheory.sub_le_callPayoff K (S₀ * x₂)
      have h2' := ProbabilityTheory.sub_le_callPayoff K (S₀ * x₂⁻¹)
      have hsum : x₁ + x₁⁻¹ ≤ x₂ + x₂⁻¹ := by
        have hdiff : (x₂ + x₂⁻¹) - (x₁ + x₁⁻¹) = (x₂ - x₁) * (x₁ * x₂ - 1) / (x₁ * x₂) := by
          field_simp [hx₁_pos.ne', hx₂_pos.ne']
          ring
        have h12 : 1 ≤ x₁ * x₂ := by
          calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
            _ ≤ x₁ * x₂ := mul_le_mul hx₁ (hx₁.trans hx₁₂) zero_le_one (le_trans zero_le_one hx₁)
        have hpos : 0 ≤ (x₂ - x₁) * (x₁ * x₂ - 1) / (x₁ * x₂) :=
          div_nonneg (mul_nonneg (sub_nonneg.mpr hx₁₂) (sub_nonneg.mpr h12))
            (mul_pos hx₁_pos hx₂_pos).le
        linarith
      nlinarith

/-- Monotonicity of `paperBinomCallPrice N S₀ K 0 T` with respect to nonnegative volatility
`σ ∈ Set.Ici 0` when `0 < S₀`. -/
theorem monoOn_paperBinomCallPrice_zero_rate (N : ℕ) {S₀ : ℝ} (hS₀ : 0 < S₀) (K T : ℝ) :
    MonotoneOn (paperBinomCallPrice N S₀ K 0 T) (Set.Ici 0) := by
  intro σ₁ hσ₁ σ₂ hσ₂ hσ₁₂
  change 0 ≤ σ₁ at hσ₁
  change 0 ≤ σ₂ at hσ₂
  rw [paperBinomCallPrice_def, paperBinomCallPrice_def,
    latticeBackwardPrice_zero_eq_sum, latticeBackwardPrice_zero_eq_sum]
  have hR : binomGrossRate 0 (T / N) = 1 := by simp [binomGrossRate_apply]
  rw [hR, one_pow, inv_one, one_mul, one_mul, paperLinearUpProb_zero_rate,
    paperLinearUpProb_zero_rate]
  by_cases hdt : 0 < T / N
  · have hsq : 0 < √(T / N) := Real.sqrt_pos.mpr hdt
    have hdouble : ∀ σ : ℝ,
        2 * ∑ j ∈ range (N + 1),
          (N.choose j : ℝ) * (1 / 2 : ℝ) ^ j * (1 - (1 / 2 : ℝ)) ^ (N - j) *
            ProbabilityTheory.callPayoff K
              (S₀ * binomUp σ (T / N) ^ j * binomDown σ (T / N) ^ (N - j)) =
        ∑ j ∈ range (N + 1),
          (N.choose j : ℝ) * (1 / 2 : ℝ) ^ N *
            (ProbabilityTheory.callPayoff K
                (S₀ * binomUp σ (T / N) ^ j * binomDown σ (T / N) ^ (N - j)) +
              ProbabilityTheory.callPayoff K
                (S₀ * binomUp σ (T / N) ^ (N - j) * binomDown σ (T / N) ^ j)) := by
      intro σ
      let f : ℕ → ℝ := fun j ↦
        (N.choose j : ℝ) * (1 / 2 : ℝ) ^ j * (1 - (1 / 2 : ℝ)) ^ (N - j) *
          ProbabilityTheory.callPayoff K
            (S₀ * binomUp σ (T / N) ^ j * binomDown σ (T / N) ^ (N - j))
      have hrefl : ∑ j ∈ range (N + 1), f j = ∑ j ∈ range (N + 1), f (N - j) := by
        simpa using (sum_range_reflect f (N + 1)).symm
      rw [two_mul]
      conv_lhs => rhs; rw [hrefl]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j hj ↦ ?_
      have hjN : j ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hsub : N - (N - j) = j := by omega
      have hch : (N.choose (N - j) : ℝ) = (N.choose j : ℝ) := by
        exact_mod_cast Nat.choose_symm hjN
      have hpow1 : (1 / 2 : ℝ) ^ j * (1 - (1 / 2 : ℝ)) ^ (N - j) = (1 / 2 : ℝ) ^ N := by
        rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 from by norm_num, ← pow_add, Nat.add_sub_of_le hjN]
      have hpow2 : (1 / 2 : ℝ) ^ (N - j) * (1 - (1 / 2 : ℝ)) ^ j = (1 / 2 : ℝ) ^ N := by
        rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 from by norm_num, ← pow_add, Nat.sub_add_cancel hjN]
      dsimp only [f]
      rw [hsub, hch]
      set p1 := ProbabilityTheory.callPayoff K
        (S₀ * binomUp σ (T / N) ^ j * binomDown σ (T / N) ^ (N - j))
      set p2 := ProbabilityTheory.callPayoff K
        (S₀ * binomUp σ (T / N) ^ (N - j) * binomDown σ (T / N) ^ j)
      calc (N.choose j : ℝ) * (1 / 2 : ℝ) ^ j * (1 - (1 / 2 : ℝ)) ^ (N - j) * p1 +
            (N.choose j : ℝ) * (1 / 2 : ℝ) ^ (N - j) * (1 - (1 / 2 : ℝ)) ^ j * p2
          = (N.choose j : ℝ) * ((1 / 2 : ℝ) ^ j * (1 - (1 / 2 : ℝ)) ^ (N - j)) * p1 +
            (N.choose j : ℝ) * ((1 / 2 : ℝ) ^ (N - j) * (1 - (1 / 2 : ℝ)) ^ j) * p2 := by ring
        _ = (N.choose j : ℝ) * (1 / 2 : ℝ) ^ N * (p1 + p2) := by rw [hpow1, hpow2]; ring
    suffices h2 :
        2 * ∑ j ∈ range (N + 1),
          (N.choose j : ℝ) * (1 / 2 : ℝ) ^ j * (1 - (1 / 2 : ℝ)) ^ (N - j) *
            ProbabilityTheory.callPayoff K
              (S₀ * binomUp σ₁ (T / N) ^ j * binomDown σ₁ (T / N) ^ (N - j)) ≤
        2 * ∑ j ∈ range (N + 1),
          (N.choose j : ℝ) * (1 / 2 : ℝ) ^ j * (1 - (1 / 2 : ℝ)) ^ (N - j) *
            ProbabilityTheory.callPayoff K
              (S₀ * binomUp σ₂ (T / N) ^ j * binomDown σ₂ (T / N) ^ (N - j)) by
      linarith
    rw [hdouble σ₁, hdouble σ₂]
    refine sum_le_sum fun j hj ↦ ?_
    have hjN : j ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hj)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hprod_pair : ∀ (σ : ℝ) (a b : ℕ),
        (binomUp σ (T / N) ^ a * binomDown σ (T / N) ^ b =
          Real.exp (((a : ℝ) - (b : ℝ)) * (σ * √(T / N)))) ∧
        (binomUp σ (T / N) ^ b * binomDown σ (T / N) ^ a =
          (Real.exp (((a : ℝ) - (b : ℝ)) * (σ * √(T / N))))⁻¹) := by
      intro σ a b
      rw [binomUp_apply, binomDown_apply, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
        ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_neg]
      constructor <;> congr 1 <;> ring
    have hsymm_step : ∀ a b : ℕ, b ≤ a →
        ProbabilityTheory.callPayoff K
            (S₀ * (binomUp σ₁ (T / N) ^ a * binomDown σ₁ (T / N) ^ b)) +
          ProbabilityTheory.callPayoff K
            (S₀ * (binomUp σ₁ (T / N) ^ b * binomDown σ₁ (T / N) ^ a)) ≤
        ProbabilityTheory.callPayoff K
            (S₀ * (binomUp σ₂ (T / N) ^ a * binomDown σ₂ (T / N) ^ b)) +
          ProbabilityTheory.callPayoff K
            (S₀ * (binomUp σ₂ (T / N) ^ b * binomDown σ₂ (T / N) ^ a)) := by
      intro a b hba
      set d_idx : ℕ := a - b
      have hd_cast : ((a : ℝ) - (b : ℝ)) = (d_idx : ℝ) := (Nat.cast_sub hba).symm
      let x₁ : ℝ := Real.exp ((d_idx : ℝ) * (σ₁ * √(T / N)))
      let x₂ : ℝ := Real.exp ((d_idx : ℝ) * (σ₂ * √(T / N)))
      have hx₁ : 1 ≤ x₁ := Real.one_le_exp (by positivity)
      have hx₁₂ : x₁ ≤ x₂ := Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hσ₁₂ hsq.le) (Nat.cast_nonneg _))
      have h1a := (hprod_pair σ₁ a b).1; have h1b := (hprod_pair σ₁ a b).2
      have h2a := (hprod_pair σ₂ a b).1; have h2b := (hprod_pair σ₂ a b).2
      rw [hd_cast] at h1a h1b h2a h2b
      rw [h1a, h1b, h2a, h2b]
      exact symmCallPayoff_mono hS₀ K hx₁ hx₁₂
    rw [mul_assoc S₀, mul_assoc S₀, mul_assoc S₀, mul_assoc S₀]
    rcases le_total (N - j) j with hle | hle
    · exact hsymm_step j (N - j) hle
    · linarith [hsymm_step (N - j) j hle]
  · have hsq : √(T / N) = 0 := Real.sqrt_eq_zero_of_nonpos (not_lt.mp hdt)
    simp [binomUp_apply, binomDown_apply, hsq]

/-- **Zero-rate implied volatility underestimation**: when `r = 0`, `1 ≤ N`, `0 < S₀`, `0 < T`,
`0 < σ_lin`, `0 < σ_crr`, and `K` lies strictly inside the CRR terminal support
(`S₀ * binomDown σ_crr (T / N) ^ N < K < S₀ * binomUp σ_crr (T / N) ^ N`), matching the exact CRR
option price `paperBinomCallPrice N S₀ K 0 T σ_lin = crrBinomCallPrice N S₀ K 0 T σ_crr` implies
`σ_lin < σ_crr`. -/
theorem paperImpliedVol_lt_crrImpliedVol {N : ℕ} (hN : 1 ≤ N)
    {S₀ K T σ_lin σ_crr : ℝ} (hS₀ : 0 < S₀) (hT : 0 < T)
    (hσ_lin : 0 < σ_lin) (hσ_crr : 0 < σ_crr)
    (hlow : S₀ * binomDown σ_crr (T / N) ^ N < K)
    (hhigh : K < S₀ * binomUp σ_crr (T / N) ^ N)
    (heq : paperBinomCallPrice N S₀ K 0 T σ_lin = crrBinomCallPrice N S₀ K 0 T σ_crr) :
    σ_lin < σ_crr := by
  by_contra hle; push Not at hle
  have hmono := monoOn_paperBinomCallPrice_zero_rate N hS₀ K T hσ_crr.le hσ_lin.le hle
  have hlt := crrBinomCallPrice_lt_paperBinomCallPrice_zero_rate hN hS₀ hT hσ_crr hlow hhigh
  linarith

end SymmetryAndUnderestimation

/-! ### Geometric Brownian motion log-step matching and non-zero-rate bounds -/

section GeometricBrownianMotionStepMatch

/-- Natural logarithm of the multiplicative up-step factor `binomUp σ dt = exp(σ * √dt)`. -/
theorem log_binomUp_eq (σ dt : ℝ) : Real.log (binomUp σ dt) = σ * √dt := by
  rw [binomUp_apply, Real.log_exp]

/-- Natural logarithm of the multiplicative down-step factor `binomDown σ dt = exp(-σ * √dt)`. -/
theorem log_binomDown_eq (σ dt : ℝ) : Real.log (binomDown σ dt) = -σ * √dt := by
  rw [binomDown_apply, Real.log_exp]

/-- Under `q = crrUpProb r σ dt`, the second moment of the single-step CRR log-return
`X ∈ {σ * √dt, -σ * √dt}` matches the continuous-time diffusion variance `σ ^ 2 * dt` for
`0 ≤ dt`. -/
theorem crr_log_return_second_moment (r σ : ℝ) {dt : ℝ} (hdt : 0 ≤ dt) :
    crrUpProb r σ dt * (σ * √dt) ^ 2 + (1 - crrUpProb r σ dt) * (-σ * √dt) ^ 2 =
      σ ^ 2 * dt := by
  calc
    crrUpProb r σ dt * (σ * √dt) ^ 2 + (1 - crrUpProb r σ dt) * (-σ * √dt) ^ 2
        = σ ^ 2 * (√dt) ^ 2 := by ring
    _ = σ ^ 2 * dt := by rw [Real.sq_sqrt hdt]

/-- Exact log-increment formula for `S = TauCeti.Probability.geometricBrownianMotion s μ σ W`:
when `0 < s` and `W 0 ω = 0`, `Real.log (S t ω / s) = (μ - σ ^ 2 / 2) * t + σ * (W t ω - W 0 ω)`. -/
theorem geometricBrownianMotion_log_increment {Ω : Type*} {s : ℝ} (hs : 0 < s)
    (μ σ : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) {ω : Ω} (hW0 : W 0 ω = 0) :
    Real.log (TauCeti.Probability.geometricBrownianMotion s μ σ W t ω / s) =
      (μ - σ ^ 2 / 2) * (t : ℝ) + σ * (W t ω - W 0 ω) := by
  rw [TauCeti.Probability.geometricBrownianMotion_def, mul_div_cancel_left₀ _ hs.ne',
    Real.log_exp, hW0, sub_zero]

/-- Breakdown of the linearized up-probability outside the CRR no-arbitrage regime: for any
`0 < σ`, `0 < dt`, and `σ < |r| * √dt`, `paperLinearUpProb r σ dt ∉ Set.Icc (0 : ℝ) 1`. -/
theorem paperLinearUpProb_not_mem_Icc {r σ dt : ℝ} (hσ : 0 < σ) (hdt : 0 < dt)
    (hrσ : σ < |r| * √dt) :
    paperLinearUpProb r σ dt ∉ Set.Icc (0 : ℝ) 1 := by
  rw [Set.mem_Icc, paperLinearUpProb_apply, not_and_or]
  have h2σ : 0 < 2 * σ := by positivity
  have hsq : 0 < √dt := Real.sqrt_pos.mpr hdt
  rcases le_total 0 r with hr | hr
  · right
    rw [abs_of_nonneg hr] at hrσ
    have hgt : 1 / 2 < (r * √dt) / (2 * σ) := by
      rw [div_lt_div_iff₀ two_pos h2σ]; nlinarith
    linarith
  · left
    rw [abs_of_nonpos hr] at hrσ
    have hlt : (r * √dt) / (2 * σ) < -(1 / 2) := by
      rw [div_lt_iff₀ h2σ]; nlinarith
    linarith

end GeometricBrownianMotionStepMatch

/-! ### Concrete intended-domain lattice witnesses -/

section Witnesses

/-- Single-step (`N = 1`) intended-domain witness with `S₀ = 100`, `K = 100`, `r = 0`, `T = 1`,
and volatility `σ = 1 / 5`: the exact CRR up-probability lies strictly below `1 / 2`, the
linearized single-step call price equals `50 * (exp(1 / 5) - 1) > 0`, and
`crrBinomCallPrice 1 100 100 0 1 (1 / 5) < paperBinomCallPrice 1 100 100 0 1 (1 / 5)`. -/
theorem exists_nontrivial_single_step_binomial_witness :
    (0 < crrUpProb 0 (1 / 5) 1 ∧ crrUpProb 0 (1 / 5) 1 < 1 / 2) ∧
      paperLinearUpProb 0 (1 / 5) 1 = 1 / 2 ∧
      paperBinomCallPrice 1 100 100 0 1 (1 / 5) = 50 * (Real.exp (1 / 5) - 1) ∧
      0 < paperBinomCallPrice 1 100 100 0 1 (1 / 5) ∧
      crrBinomCallPrice 1 100 100 0 1 (1 / 5) < paperBinomCallPrice 1 100 100 0 1 (1 / 5) := by
  have hprob := crrUpProb_zero_rate_lt_half (by norm_num : (0 : ℝ) < 1 / 5) zero_lt_one
  have hlin : paperLinearUpProb 0 (1 / 5) 1 = 1 / 2 := paperLinearUpProb_zero_rate _ _
  have hprice : paperBinomCallPrice 1 100 100 0 1 (1 / 5) = 50 * (Real.exp (1 / 5) - 1) := by
    rw [paperSingleStepCallPrice_eq 100 100 0 1 (1 / 5) (by norm_num) (by norm_num)]
    simp only [neg_zero, Real.exp_zero, one_mul, Real.sqrt_one, mul_one, zero_div,
      add_zero, sub_zero]
    have h1 : 100 * Real.exp (1 / 5) - 100 ≥ 0 := by
      have : 1 ≤ Real.exp (1 / 5) := Real.one_le_exp (by norm_num); linarith
    have h2 : 100 * Real.exp (-(1 / 5)) - 100 ≤ 0 := by
      have : Real.exp (-(1 / 5)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num); linarith
    rw [max_eq_left h1, max_eq_right h2]; ring
  have hpos : 0 < paperBinomCallPrice 1 100 100 0 1 (1 / 5) := by
    rw [hprice]; have : 1 < Real.exp (1 / 5) := Real.one_lt_exp_iff.mpr (by norm_num); linarith
  have hlow : (100 : ℝ) * binomDown (1 / 5) (1 / (1 : ℕ)) ^ 1 < 100 := by
    simp only [Nat.cast_one, div_one, binomDown_apply, Real.sqrt_one, mul_one, pow_one]
    have : Real.exp (-(1 / 5)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num); linarith
  have hhigh : (100 : ℝ) < 100 * binomUp (1 / 5) (1 / (1 : ℕ)) ^ 1 := by
    simp only [Nat.cast_one, div_one, binomUp_apply, Real.sqrt_one, mul_one, pow_one]
    have : 1 < Real.exp (1 / 5) := Real.one_lt_exp_iff.mpr (by norm_num); linarith
  have hlt := crrBinomCallPrice_lt_paperBinomCallPrice_zero_rate (N := 1) le_rfl
    (by norm_num) zero_lt_one (by norm_num) hlow hhigh
  exact ⟨hprob, hlin, hprice, hpos, hlt⟩

/-- Two-step (`N = 2`) intended-domain witness with `S₀ = 100`, `K = 100`, `r = 0`, `T = 2`,
and volatility `σ = 1 / 5`: the in-the-money threshold is `itmThreshold 100 100 (1 / 5) 1 2 = 1`,
the two-step linearized call price equals `25 * (exp(2 / 5) - 1)`, and
`crrBinomCallPrice 2 100 100 0 2 (1 / 5) < paperBinomCallPrice 2 100 100 0 2 (1 / 5)`. -/
theorem exists_nontrivial_two_step_binomial_witness :
    itmThreshold 100 100 (1 / 5) 1 2 = 1 ∧
      paperBinomCallPrice 2 100 100 0 2 (1 / 5) = 25 * (Real.exp (2 / 5) - 1) ∧
      crrBinomCallPrice 2 100 100 0 2 (1 / 5) < paperBinomCallPrice 2 100 100 0 2 (1 / 5) := by
  have hitm : itmThreshold 100 100 (1 / 5) 1 2 = 1 := by simp [itmThreshold_apply]
  have hprice : paperBinomCallPrice 2 100 100 0 2 (1 / 5) = 25 * (Real.exp (2 / 5) - 1) := by
    rw [paperBinomCallPrice_def, latticeBackwardPrice_zero_eq_sum]
    have hdt : (2 : ℝ) / ((2 : ℕ) : ℝ) = 1 := by norm_num
    rw [hdt, paperLinearUpProb_zero_rate]
    have hR : binomGrossRate 0 1 = 1 := by simp [binomGrossRate_apply]
    rw [hR, one_pow, inv_one, one_mul, sum_range_succ, sum_range_succ, sum_range_one]
    simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.cast_one,
      Nat.cast_ofNat, pow_zero, pow_one, mul_one, one_mul, Nat.sub_zero, Nat.sub_self,
      ProbabilityTheory.callPayoff_apply, binomUp_apply, binomDown_apply, Real.sqrt_one]
    have hmul : (100 : ℝ) * Real.exp (1 / 5) * Real.exp (-(1 / 5)) ^ (2 - 1) = 100 := by
      rw [show 2 - 1 = 1 from rfl, pow_one, mul_assoc, ← Real.exp_add]; simp
    have hpow2 : (100 : ℝ) * Real.exp (1 / 5) ^ 2 = 100 * Real.exp (2 / 5) := by
      rw [← Real.exp_nat_mul]; norm_num
    have hpow0 : (100 : ℝ) * Real.exp (-(1 / 5)) ^ 2 ≤ 100 := by
      have : Real.exp (-(1 / 5)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      have : Real.exp (-(1 / 5)) ^ 2 ≤ 1 ^ 2 :=
        sq_le_sq' (by linarith [Real.exp_pos (-(1 / 5))]) this
      linarith
    have hge : 0 ≤ (100 : ℝ) * Real.exp (2 / 5) - 100 := by
      have : 1 ≤ Real.exp (2 / 5) := Real.one_le_exp (by norm_num); linarith
    rw [hmul, hpow2, max_eq_right (by linarith), max_eq_right (by norm_num), max_eq_left hge]
    ring
  have hlow : (100 : ℝ) * binomDown (1 / 5) (2 / (2 : ℕ)) ^ 2 < 100 := by
    have hdt : (2 : ℝ) / ((2 : ℕ) : ℝ) = 1 := by norm_num
    rw [hdt, binomDown_apply, Real.sqrt_one, mul_one, ← Real.exp_nat_mul]
    have : Real.exp (((2 : ℕ) : ℝ) * -(1 / 5)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  have hhigh : (100 : ℝ) < 100 * binomUp (1 / 5) (2 / (2 : ℕ)) ^ 2 := by
    have hdt : (2 : ℝ) / ((2 : ℕ) : ℝ) = 1 := by norm_num
    rw [hdt, binomUp_apply, Real.sqrt_one, mul_one, ← Real.exp_nat_mul]
    have : 1 < Real.exp (((2 : ℕ) : ℝ) * (1 / 5)) := Real.one_lt_exp_iff.mpr (by norm_num)
    linarith
  have hlt := crrBinomCallPrice_lt_paperBinomCallPrice_zero_rate (N := 2) (by omega)
    (by norm_num) (by norm_num) (by norm_num) hlow hhigh
  exact ⟨hitm, hprice, hlt⟩

/-- Ten-layer (`N = 10`) lattice witness with `S₀ = 150`, `K = 150`, `r = 0`, maturity
`T = 90 / 365`, and volatility `σ = 1 / 5`: the exact CRR call price is strictly smaller than
`paperTenLayerCallPrice 150 150 0 (90 / 365) (1 / 5)`, and any positive implied volatility
`σ_lin > 0` matching that CRR option price under `paperTenLayerCallPrice` satisfies
`σ_lin < 1 / 5`. -/
theorem exists_nontrivial_ten_layer_lattice_witness :
    crrBinomCallPrice 10 150 150 0 (90 / 365) (1 / 5) <
        paperTenLayerCallPrice 150 150 0 (90 / 365) (1 / 5) ∧
      ∀ σ_lin : ℝ, 0 < σ_lin →
        paperTenLayerCallPrice 150 150 0 (90 / 365) σ_lin =
          crrBinomCallPrice 10 150 150 0 (90 / 365) (1 / 5) →
        σ_lin < 1 / 5 := by
  have hdt : (0 : ℝ) < (90 / 365) / (10 : ℕ) := by norm_num
  have hlow : (150 : ℝ) * binomDown (1 / 5) ((90 / 365) / (10 : ℕ)) ^ 10 < 150 := by
    have hd1 : binomDown (1 / 5) ((90 / 365) / (10 : ℕ)) < 1 := by
      rw [binomDown_apply, Real.exp_lt_one_iff]
      exact mul_neg_of_neg_of_pos (by norm_num) (Real.sqrt_pos.mpr hdt)
    have hpow : binomDown (1 / 5) ((90 / 365) / (10 : ℕ)) ^ 10 < 1 :=
      pow_lt_one₀ (binomDown_pos _ _).le hd1 (by omega)
    linarith
  have hhigh : (150 : ℝ) < 150 * binomUp (1 / 5) ((90 / 365) / (10 : ℕ)) ^ 10 := by
    have hu1 : 1 < binomUp (1 / 5) ((90 / 365) / (10 : ℕ)) := by
      rw [binomUp_apply, Real.one_lt_exp_iff]
      exact mul_pos (by norm_num) (Real.sqrt_pos.mpr hdt)
    have hpow : 1 < binomUp (1 / 5) ((90 / 365) / (10 : ℕ)) ^ 10 :=
      one_lt_pow₀ hu1 (by omega)
    linarith
  have hlt : crrBinomCallPrice 10 150 150 0 (90 / 365) (1 / 5) <
      paperTenLayerCallPrice 150 150 0 (90 / 365) (1 / 5) := by
    rw [paperTenLayerCallPrice_apply]
    exact crrBinomCallPrice_lt_paperBinomCallPrice_zero_rate (N := 10) (by omega)
      (by norm_num) (by norm_num) (by norm_num) hlow hhigh
  refine ⟨hlt, fun σ_lin hσ_lin heq ↦ ?_⟩
  rw [paperTenLayerCallPrice_apply] at heq
  exact paperImpliedVol_lt_crrImpliedVol (N := 10) (by omega) (by norm_num) (by norm_num)
    hσ_lin (by norm_num) hlow hhigh heq

end Witnesses

end Papers.arxiv_2207_09033
