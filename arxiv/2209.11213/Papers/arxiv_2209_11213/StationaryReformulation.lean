module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Karim Banawan, Ahmed Arafa, and Karim G. Seddik, "Timely Multi-Process Estimation with Erasures",
arXiv:2209.11213 (v1), https://arxiv.org/abs/2209.11213. Original paper copyright (c) 2022 Karim
Banawan, Ahmed Arafa, and Karim G. Seddik, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2209_11213.SystemModel
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Stationary Waiting Policies and Single-Wait Problem Reformulation

This module formalizes Section III of Banawan, Arafa, and Seddik, *"Timely Multi-Process
Estimation with Erasures"* (`arXiv:2209.11213v1`), covering stationary waiting policies under
Maximum-Age-First (MAF) scheduling, the typical epoch duration and MSE integral representation,
probabilistic Wald identities, the strong-law and dominated-convergence renewal limit for the
sampling frequency constraint, Lemma 1 (structural equivalence between multi-wait stationary
policies and single epoch-initial waiting policies on a probability space), and Remark 1
(constraint inactivity and binding monotonicity in $\epsilon$).

## Main declarations

* `Papers.arxiv_2209_11213.attemptSamplingTimestamp`,
  `Papers.arxiv_2209_11213.processStageDelivery`,
  `Papers.arxiv_2209_11213.interReceptionEpoch`: Eq. (12)–(13) attempt and delivery timestamps.
* `Papers.arxiv_2209_11213.totalEpochWaiting`, `Papers.arxiv_2209_11213.totalEpochService`,
  `Papers.arxiv_2209_11213.stationaryEpochGamma`: Eq. (14) typical epoch duration decomposition.
* `Papers.arxiv_2209_11213.epochMSEIntegral`,
  `Papers.arxiv_2209_11213.epochMSEIntegral_closed_form`,
  `Papers.arxiv_2209_11213.integral_epochMSEIntegral_expMeasure`,
  `Papers.arxiv_2209_11213.stationaryAvgMSE`: Eq. (15) epoch MSE integral and exponential
  expectation.
* `Papers.arxiv_2209_11213.singleWaitPolicy`,
  `Papers.arxiv_2209_11213.policyStationaryAvgMSE`,
  `Papers.arxiv_2209_11213.oneWaitStationaryAvgMSE`: multi-wait and single-wait stationary MSE
  objectives over a probability space $(\Omega, P)$.
* `Papers.arxiv_2209_11213.integral_sum_range_of_indepFun_nat_of_le`,
  `Papers.arxiv_2209_11213.integral_sum_range_of_indepFun_nat`,
  `Papers.arxiv_2209_11213.wald_identity_of_indep`,
  `Papers.arxiv_2209_11213.wald_geom_service_time`: bounded and general probabilistic Wald
  identities for nonnegative random sums on $(\Omega, P)$.
* `Papers.arxiv_2209_11213.ae_tendsto_renewalEpochRatio_of_slln`,
  `Papers.arxiv_2209_11213.integrable_of_renewal_sandwich`,
  `Papers.arxiv_2209_11213.tendsto_expected_samplingTime_div_of_renewal`: strong law of large
  numbers and unconditional renewal sampling-rate limit (Eqs. (17)–(21)).
* `Papers.arxiv_2209_11213.MeetsOneWaitConstraint`,
  `Papers.arxiv_2209_11213.meetsStochasticMAFSamplingConstraint_iff_meetsOneWaitConstraint`,
  `meetsStochasticMAFSamplingConstraint_iff_meetsOneWaitConstraint_of_epoch`:
  direct stochastic reduction from `MeetsStochasticMAFSamplingConstraint` to
  `MeetsOneWaitConstraint`.
* `Papers.arxiv_2209_11213.lemma1_oneWait_problem_equiv`,
  `Papers.arxiv_2209_11213.lemma1_stochasticMAF_singleWait_equiv`: Lemma 1 equivalence between
  multi-wait stationary MSE optimization and single epoch-initial wait optimization.
* `Papers.arxiv_2209_11213.remark1_constraint_inactive_of_mu_lt_fmax`,
  `Papers.arxiv_2209_11213.bindingAvgWait`,
  `Papers.arxiv_2209_11213.remark1_strictMonoOn_bindingAvgWait_eps`: Remark 1.

## Source correspondence

* Section III, Eq. (12) (lines 135–137): `attemptSamplingTimestamp`, `processStageDelivery`,
  `attemptSamplingTimestamp_add_service_eq_processStageDelivery`.
* Section III, Eq. (13) (lines 139–141): `interReceptionEpoch`.
* Section III, Eq. (14) (lines 144–146): `totalEpochWaiting`, `totalEpochService`,
  `stationaryEpochGamma`, `stationaryEpochGamma_eq_add`.
* Section III, Eq. (15) (, lines 148–151): `epochMSEIntegral`,
  `integral_delivery_to_delivery_add_gamma`, `epochMSEIntegral_closed_form`,
  `integral_exp_neg_two_mul_expMeasure`, `integral_epochMSEIntegral_expMeasure`,
  `stationaryAvgMSE`.
* Section III, Lemma 1 (, ,
  , , Eqs. (16)–(21), lines 155–184):
  `singleWaitPolicy`, `policyStationaryAvgMSE`, `oneWaitStationaryAvgMSE`,
  `integral_sum_range_of_indepFun_nat_of_le`, `integral_sum_range_of_indepFun_nat`,
  `wald_identity_of_indep`, `wald_geom_service_time`, `wald_service_time_identity`,
  `ae_tendsto_renewalEpochRatio_of_slln`, `tendsto_expected_samplingTime_div_of_renewal`,
  `tendsto_sampling_constraint_slln_wald`, `MeetsOneWaitConstraint`,
  `meetsStochasticMAFSamplingConstraint_iff_meetsOneWaitConstraint`,
  `meetsStochasticMAFSamplingConstraint_iff_meetsOneWaitConstraint_of_epoch`,
  `lemma1_oneWait_problem_equiv`, `lemma1_stochasticMAF_singleWait_equiv`.
* Section III, Remark 1 (, lines 186–190):
  `remark1_constraint_inactive_of_mu_lt_fmax`, `remark1_constraint_inactive_of_mu_le_fmax`,
  `bindingAvgWait`, `remark1_bindingAvgWait_pos`, `remark1_strictMonoOn_bindingAvgWait_eps`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_11213

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology

/-! ### 1. Waiting Times, Attempt Sampling Timestamps, and Epoch Duration -/

/-- Sampling timestamp of the `(m + 1)`-th transmission attempt (`0`-indexed by `m : ℕ`) of a
process stage starting after previous delivery timestamp `D_prev`, with per-attempt service times
`Y : ℕ → ℝ` and waiting times `W : ℕ → ℝ` (Eq. (12)). -/
def attemptSamplingTimestamp (D_prev : ℝ) (Y W : ℕ → ℝ) (m : ℕ) : ℝ :=
  D_prev + (∑ j ∈ Finset.range m, Y j) + (∑ j ∈ Finset.range (m + 1), W j)

/-- Unfolding lemma for `attemptSamplingTimestamp`. -/
theorem attemptSamplingTimestamp_def (D_prev : ℝ) (Y W : ℕ → ℝ) (m : ℕ) :
    attemptSamplingTimestamp D_prev Y W m =
      D_prev + (∑ j ∈ Finset.range m, Y j) + (∑ j ∈ Finset.range (m + 1), W j) := by rfl

/-- The first attempt timestamp (`m = 0`) equals `D_prev + W 0`. -/
@[simp, grind =]
theorem attemptSamplingTimestamp_zero (D_prev : ℝ) (Y W : ℕ → ℝ) :
    attemptSamplingTimestamp D_prev Y W 0 = D_prev + W 0 := by simp [attemptSamplingTimestamp_def]

/-- Delivery timestamp at the conclusion of a process stage after `M` transmission attempts. -/
def processStageDelivery (D_prev : ℝ) (Y W : ℕ → ℝ) (M : ℕ) : ℝ :=
  D_prev + ∑ j ∈ Finset.range M, (W j + Y j)

/-- Unfolding lemma for `processStageDelivery`. -/
theorem processStageDelivery_def (D_prev : ℝ) (Y W : ℕ → ℝ) (M : ℕ) :
    processStageDelivery D_prev Y W M = D_prev + ∑ j ∈ Finset.range M, (W j + Y j) := by rfl

/-- Zero transmission attempts leave the stage delivery timestamp at `D_prev`. -/
@[simp, grind =]
theorem processStageDelivery_zero (D_prev : ℝ) (Y W : ℕ → ℝ) :
    processStageDelivery D_prev Y W 0 = D_prev := by simp [processStageDelivery_def]

/-- Incrementing the number of attempts advances the stage delivery timestamp by `W m + Y m`. -/
theorem processStageDelivery_succ (D_prev : ℝ) (Y W : ℕ → ℝ) (m : ℕ) :
    processStageDelivery D_prev Y W (m + 1) = processStageDelivery D_prev Y W m + W m + Y m := by
  rw [processStageDelivery_def, processStageDelivery_def, Finset.sum_range_succ]; ring

/-- Adding the `(m + 1)`-th attempt's service time `Y m` to its sampling timestamp yields the
delivery timestamp after `m + 1` attempts. -/
theorem attemptSamplingTimestamp_add_service_eq_processStageDelivery
    (D_prev : ℝ) (Y W : ℕ → ℝ) (m : ℕ) :
    attemptSamplingTimestamp D_prev Y W m + Y m = processStageDelivery D_prev Y W (m + 1) := by
  rw [attemptSamplingTimestamp_def, processStageDelivery_def, Finset.sum_add_distrib,
    Finset.sum_range_succ (fun j ↦ Y j) m]; ring

/-- Inter-reception epoch duration $\Gamma_i^{[k]} = D_{i+1}^{[k]} - D_i^{[k]}$ (Eq. (13)). -/
def interReceptionEpoch (D_cur D_next : ℝ) : ℝ := D_next - D_cur

/-- Unfolding lemma for `interReceptionEpoch`. -/
theorem interReceptionEpoch_def (D_cur D_next : ℝ) :
    interReceptionEpoch D_cur D_next = D_next - D_cur := by rfl

/-- Equal delivery timestamps produce zero inter-reception epoch duration. -/
@[simp, grind =]
theorem interReceptionEpoch_self (D : ℝ) : interReceptionEpoch D D = 0 := sub_self D

/-- Adding the inter-reception epoch duration to `D_cur` recovers `D_next`. -/
@[simp, grind =]
theorem add_interReceptionEpoch (D_cur D_next : ℝ) :
    D_cur + interReceptionEpoch D_cur D_next = D_next := add_sub_cancel D_cur D_next

/-- Total waiting time $W = \sum_{k=1}^K \sum_{m=1}^{M^{[k]}} W^{[k]}(m)$ in a typical epoch. -/
def totalEpochWaiting {K : ℕ} (M : Fin K → ℕ) (W : Fin K → ℕ → ℝ) : ℝ :=
  ∑ k : Fin K, ∑ m ∈ Finset.range (M k), W k m

/-- Unfolding lemma for `totalEpochWaiting`. -/
theorem totalEpochWaiting_def {K : ℕ} (M : Fin K → ℕ) (W : Fin K → ℕ → ℝ) :
    totalEpochWaiting M W = ∑ k : Fin K, ∑ m ∈ Finset.range (M k), W k m := by rfl

/-- Total waiting time is nonnegative when all per-attempt waiting times are nonnegative. -/
theorem totalEpochWaiting_nonneg {K : ℕ} (M : Fin K → ℕ) {W : Fin K → ℕ → ℝ}
    (hW : ∀ k m, 0 ≤ W k m) : 0 ≤ totalEpochWaiting M W :=
  Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun m _ ↦ hW k m

/-- Total service time $\tilde{Y} = \sum_{k=1}^K \sum_{m=1}^{M^{[k]}} Y^{[k]}(m)$ in an epoch. -/
def totalEpochService {K : ℕ} (M : Fin K → ℕ) (Y : Fin K → ℕ → ℝ) : ℝ :=
  ∑ k : Fin K, ∑ m ∈ Finset.range (M k), Y k m

/-- Unfolding lemma for `totalEpochService`. -/
theorem totalEpochService_def {K : ℕ} (M : Fin K → ℕ) (Y : Fin K → ℕ → ℝ) :
    totalEpochService M Y = ∑ k : Fin K, ∑ m ∈ Finset.range (M k), Y k m := by rfl

/-- Total service time is nonnegative when all per-attempt service times are nonnegative. -/
theorem totalEpochService_nonneg {K : ℕ} (M : Fin K → ℕ) {Y : Fin K → ℕ → ℝ}
    (hY : ∀ k m, 0 ≤ Y k m) : 0 ≤ totalEpochService M Y :=
  Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun m _ ↦ hY k m

/-- Typical epoch duration $\Gamma = \sum_{k=1}^K \sum_{m=1}^{M^{[k]}} (W^{[k]}(m) + Y^{[k]}(m))$
under stationary waiting policies and MAF scheduling (Eq. (14)). -/
def stationaryEpochGamma {K : ℕ} (M : Fin K → ℕ) (W Y : Fin K → ℕ → ℝ) : ℝ :=
  ∑ k : Fin K, ∑ m ∈ Finset.range (M k), (W k m + Y k m)

/-- Unfolding lemma for `stationaryEpochGamma`. -/
theorem stationaryEpochGamma_def {K : ℕ} (M : Fin K → ℕ) (W Y : Fin K → ℕ → ℝ) :
    stationaryEpochGamma M W Y = ∑ k : Fin K, ∑ m ∈ Finset.range (M k), (W k m + Y k m) := by rfl

/-- Decomposition $\Gamma = W + \tilde{Y}$ into total waiting time plus total service time. -/
theorem stationaryEpochGamma_eq_add {K : ℕ} (M : Fin K → ℕ) (W Y : Fin K → ℕ → ℝ) :
    stationaryEpochGamma M W Y = totalEpochWaiting M W + totalEpochService M Y := by
  simp only [stationaryEpochGamma_def, totalEpochWaiting_def, totalEpochService_def,
    ← Finset.sum_add_distrib]

/-- Nonnegativity of `stationaryEpochGamma`. -/
theorem stationaryEpochGamma_nonneg {K : ℕ} (M : Fin K → ℕ) {W Y : Fin K → ℕ → ℝ}
    (hW : ∀ k m, 0 ≤ W k m) (hY : ∀ k m, 0 ≤ Y k m) : 0 ≤ stationaryEpochGamma M W Y := by
  rw [stationaryEpochGamma_eq_add]
  exact add_nonneg (totalEpochWaiting_nonneg M hW) (totalEpochService_nonneg M hY)

/-! ### 2. Stationary Epoch MSE Integral and Exponential Expectation (Eq. (15)) -/

/-- Integral of the instantaneous OU estimation MSE over a typical epoch of length `Γ` starting
with initial delivery age `y_last = D^{[k]} - \tilde{S}^{[k]}`. -/
def epochMSEIntegral (θ_k σ_k y_last Γ : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..Γ, agePenaltyMSE θ_k σ_k (y_last + u)

/-- Unfolding lemma for `epochMSEIntegral`. -/
theorem epochMSEIntegral_def (θ_k σ_k y_last Γ : ℝ) :
    epochMSEIntegral θ_k σ_k y_last Γ =
      ∫ u in (0 : ℝ)..Γ, agePenaltyMSE θ_k σ_k (y_last + u) := by rfl

/-- Zero-length epoch yields zero MSE integral. -/
@[simp, grind =]
theorem epochMSEIntegral_zero (θ_k σ_k y_last : ℝ) :
    epochMSEIntegral θ_k σ_k y_last 0 = 0 := by simp [epochMSEIntegral_def]

/-- Translation change-of-variables converting the MSE integral over $[D_k, D_k + \Gamma]$ into
`epochMSEIntegral` with initial age $y_{\mathrm{last}} = D_k - \tilde{S}$. -/
theorem integral_delivery_to_delivery_add_gamma (θ_k σ_k D_k s_tilde Γ : ℝ) :
    (∫ t in D_k..(D_k + Γ), instMSE θ_k σ_k t s_tilde) =
      epochMSEIntegral θ_k σ_k (D_k - s_tilde) Γ := by
  have hcomp := intervalIntegral.integral_comp_add_right
    (fun t ↦ instMSE θ_k σ_k t s_tilde) D_k (a := 0) (b := Γ)
  rw [zero_add, add_comm Γ D_k] at hcomp
  rw [epochMSEIntegral_def, ← hcomp]; congr 1; ext u
  rw [instMSE_def, agePenaltyMSE_def]; ring_nf

/-- Closed-form evaluation of `epochMSEIntegral` via the fundamental theorem of calculus for
$\theta_k \ne 0$. -/
theorem epochMSEIntegral_closed_form {θ_k : ℝ} (hθ : θ_k ≠ 0) (σ_k y_last Γ : ℝ) :
    epochMSEIntegral θ_k σ_k y_last Γ = (σ_k ^ 2 / (2 * θ_k)) *
      (Γ - (1 / (2 * θ_k)) * Real.exp (-2 * θ_k * y_last) * (1 - Real.exp (-2 * θ_k * Γ))) := by
  rw [epochMSEIntegral_def]
  let F : ℝ → ℝ := fun u ↦
    (σ_k ^ 2 / (2 * θ_k)) * (u + (1 / (2 * θ_k)) * Real.exp (-2 * θ_k * (y_last + u)))
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) Γ,
      HasDerivAt F (agePenaltyMSE θ_k σ_k (y_last + u)) u := fun u _ ↦ by
    rw [agePenaltyMSE_def]
    have h1 : HasDerivAt (fun x : ℝ ↦ -2 * θ_k * (y_last + x)) (-2 * θ_k) u := by
      simpa using ((hasDerivAt_id' u).const_add y_last).const_mul (-2 * θ_k)
    have h2 : HasDerivAt (fun x : ℝ ↦ (1 / (2 * θ_k)) * Real.exp (-2 * θ_k * (y_last + x)))
        (-Real.exp (-2 * θ_k * (y_last + u))) u := by
      convert (h1.exp.const_mul (1 / (2 * θ_k))) using 1
      field_simp [mul_ne_zero two_ne_zero hθ]
    exact (by convert (hasDerivAt_id' u).add h2 using 1 :
      HasDerivAt (fun x : ℝ ↦ x + (1 / (2 * θ_k)) * Real.exp (-2 * θ_k * (y_last + x)))
        (1 - Real.exp (-2 * θ_k * (y_last + u))) u).const_mul (σ_k ^ 2 / (2 * θ_k))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by simp_rw [agePenaltyMSE_def]; fun_prop) 0 Γ)]
  dsimp [F]; rw [add_zero, mul_add (-2 * θ_k) y_last Γ, Real.exp_add]; ring

/-- Laplace transform $\mathbb{E}[e^{-2\theta_k Y}] = \frac{\mu}{2\theta_k + \mu}$ for
$Y \sim \mathrm{expMeasure}\ \mu$ ($\mu > 0$, $\theta_k > 0$). -/
theorem integral_exp_neg_two_mul_expMeasure {μ θ_k : ℝ} (hμ : 0 < μ) (hθ : 0 < θ_k) :
    ∫ y, Real.exp (-2 * θ_k * y) ∂(ProbabilityTheory.expMeasure μ) = μ / (2 * θ_k + μ) := by
  have hmgf := TauCeti.Probability.mgf_id_expMeasure hμ (t := -2 * θ_k) (by linarith)
  simp only [ProbabilityTheory.mgf, id_eq] at hmgf; rw [hmgf]; ring

/-- Expectation of `epochMSEIntegral θ_k σ_k y Γ` with respect to
$y \sim \mathrm{expMeasure}\ \mu$. -/
theorem integral_epochMSEIntegral_expMeasure {μ θ_k : ℝ} (hμ : 0 < μ) (hθ : 0 < θ_k)
    (σ_k Γ : ℝ) :
    ∫ y, epochMSEIntegral θ_k σ_k y Γ ∂(ProbabilityTheory.expMeasure μ) =
      (σ_k ^ 2 / (2 * θ_k)) *
        (Γ - (1 / (2 * θ_k)) * (μ / (2 * θ_k + μ)) * (1 - Real.exp (-2 * θ_k * Γ))) := by
  have := isProbabilityMeasure_expMeasure hμ
  let c₁ := (σ_k ^ 2 / (2 * θ_k)) * Γ
  let c₂ := (σ_k ^ 2 / (2 * θ_k)) * ((1 / (2 * θ_k)) * (1 - Real.exp (-2 * θ_k * Γ)))
  rw [show (fun y ↦ epochMSEIntegral θ_k σ_k y Γ) = fun y ↦ c₁ - c₂ * Real.exp (-2 * θ_k * y) by
      ext y; rw [epochMSEIntegral_closed_form hθ.ne']; dsimp [c₁, c₂]; ring,
    integral_sub (integrable_const c₁)
      (((TauCeti.Probability.integrable_exp_mul_expMeasure_iff hμ).mpr (by linarith)).const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_exp_neg_two_mul_expMeasure hμ hθ]
  dsimp [c₁, c₂]; ring

/-- Stationary long-term average MSE ratio $\mathbb{E}[\int \mathrm{mse}\,dt] /
\mathbb{E}[\Gamma]$ (Eq. (15)). -/
def stationaryAvgMSE (E_mse_integral E_Gamma : ℝ) : ℝ := E_mse_integral / E_Gamma

/-- Unfolding lemma for `stationaryAvgMSE`. -/
theorem stationaryAvgMSE_def (E_mse_integral E_Gamma : ℝ) :
    stationaryAvgMSE E_mse_integral E_Gamma = E_mse_integral / E_Gamma := by rfl

/-! ### 3. Single-Wait Grouping Policy -/

/-- Waiting policy concentrating all waiting `w₀` before the first attempt (`m = 0`) of stage `k₀`
and assigning zero wait to all subsequent attempts and stages. -/
def singleWaitPolicy {K : ℕ} (k₀ : Fin K) (w₀ : ℝ) (k : Fin K) (m : ℕ) : ℝ :=
  if k = k₀ ∧ m = 0 then w₀ else 0

/-- Unfolding lemma for `singleWaitPolicy`. -/
theorem singleWaitPolicy_def {K : ℕ} (k₀ : Fin K) (w₀ : ℝ) (k : Fin K) (m : ℕ) :
    singleWaitPolicy k₀ w₀ k m = if k = k₀ ∧ m = 0 then w₀ else 0 := by rfl

/-- Evaluation of `singleWaitPolicy` at the designated initial attempt `(k₀, 0)`. -/
@[simp, grind =]
theorem singleWaitPolicy_self {K : ℕ} (k₀ : Fin K) (w₀ : ℝ) :
    singleWaitPolicy k₀ w₀ k₀ 0 = w₀ := by simp [singleWaitPolicy_def]

/-- Nonnegativity of `singleWaitPolicy` when `0 ≤ w₀`. -/
theorem singleWaitPolicy_nonneg {K : ℕ} (k₀ : Fin K) {w₀ : ℝ} (hw₀ : 0 ≤ w₀)
    (k : Fin K) (m : ℕ) : 0 ≤ singleWaitPolicy k₀ w₀ k m := by
  rw [singleWaitPolicy_def]; split_ifs <;> [exact hw₀; exact le_rfl]

/-- Under `singleWaitPolicy k₀ w₀`, total epoch waiting equals `w₀` whenever `1 ≤ M k₀`. -/
theorem totalEpochWaiting_singleWaitPolicy {K : ℕ} {M : Fin K → ℕ} (k₀ : Fin K)
    (hM : 1 ≤ M k₀) (w₀ : ℝ) : totalEpochWaiting M (singleWaitPolicy k₀ w₀) = w₀ := by
  rw [totalEpochWaiting_def, Finset.sum_eq_single k₀
    (fun k _ hk ↦ Finset.sum_eq_zero fun m _ ↦ by simp [singleWaitPolicy_def, hk])
    fun hk₀ ↦ False.elim (hk₀ (Finset.mem_univ k₀))]
  exact (Finset.sum_eq_single 0 (fun m _ hm ↦ by simp [singleWaitPolicy_def, hm])
    fun h0 ↦ False.elim (h0 (Finset.mem_range.mpr hM))).trans (singleWaitPolicy_self k₀ w₀)

/-- Grouping all waiting times into a single wait at the start of the epoch preserves
`stationaryEpochGamma`. -/
theorem stationaryEpochGamma_singleWaitPolicy {K : ℕ} {M : Fin K → ℕ} (k₀ : Fin K)
    (hM : 1 ≤ M k₀) (W Y : Fin K → ℕ → ℝ) :
    stationaryEpochGamma M (singleWaitPolicy k₀ (totalEpochWaiting M W)) Y =
      stationaryEpochGamma M W Y := by
  rw [stationaryEpochGamma_eq_add, stationaryEpochGamma_eq_add,
    totalEpochWaiting_singleWaitPolicy k₀ hM]

/-- Grouping all waiting times into a single wait at the start of the epoch preserves
`epochMSEIntegral`. -/
theorem epochMSEIntegral_singleWaitPolicy {K : ℕ} {M : Fin K → ℕ} (k₀ : Fin K)
    (hM : 1 ≤ M k₀) (θ_k σ_k y_last : ℝ) (W Y : Fin K → ℕ → ℝ) :
    epochMSEIntegral θ_k σ_k y_last
        (stationaryEpochGamma M (singleWaitPolicy k₀ (totalEpochWaiting M W)) Y) =
      epochMSEIntegral θ_k σ_k y_last (stationaryEpochGamma M W Y) := by
  rw [stationaryEpochGamma_singleWaitPolicy k₀ hM]

/-- Splitting a single waiting time `W_star` into any policy `W` with
`totalEpochWaiting M W = W_star` yields epoch duration `W_star + totalEpochService M Y`. -/
theorem stationaryEpochGamma_of_totalEpochWaiting_eq {K : ℕ} {M : Fin K → ℕ}
    {W : Fin K → ℕ → ℝ} {W_star : ℝ} (hW : totalEpochWaiting M W = W_star) (Y : Fin K → ℕ → ℝ) :
    stationaryEpochGamma M W Y = W_star + totalEpochService M Y := by
  rw [stationaryEpochGamma_eq_add, hW]

/-! ### 4. Telescoping Sum, SLLN Renewal Ratio, and Wald's Identity (Eqs. (17)–(21)) -/

private theorem tendsto_sub_const_div_atTop (c : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ c / (n : ℝ)) Filter.atTop (nhds 0) := by
  simpa using tendsto_const_div_pow c 1 one_ne_zero

private theorem expected_interSampling_telescoping_div (E_S : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, (E_S (i + 1) - E_S i)) / (n : ℝ) =
      E_S n / (n : ℝ) - E_S 0 / (n : ℝ) := by rw [Finset.sum_range_sub, sub_div]

/-- The average expected inter-sampling time converges to `L` iff `E_S n / n → L`. -/
theorem tendsto_expected_interSampling_div_iff (E_S : ℕ → ℝ) (L : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, (E_S (i + 1) - E_S i)) / (n : ℝ))
        Filter.atTop (nhds L) ↔
      Filter.Tendsto (fun n : ℕ ↦ E_S n / (n : ℝ)) Filter.atTop (nhds L) := by
  simp_rw [expected_interSampling_telescoping_div]
  exact ⟨fun h ↦ by simpa using h.add (tendsto_sub_const_div_atTop (E_S 0)),
    fun h ↦ by simpa using h.sub (tendsto_sub_const_div_atTop (E_S 0))⟩

/-- Telescoping `liminf` identity Eq. (17) in `EReal`: whenever `E_S n / n → L`, the asymptotic
average inter-sampling `avgInterSamplingLiminf E_S` equals `(L : EReal)`. -/
theorem avgInterSamplingLiminf_eq_of_tendsto_div {E_S : ℕ → ℝ} {L : ℝ}
    (h : Filter.Tendsto (fun n : ℕ ↦ E_S n / (n : ℝ)) Filter.atTop (nhds L)) :
    avgInterSamplingLiminf E_S = (L : EReal) := by
  rw [avgInterSamplingLiminf_def]
  exact (EReal.continuous_coe_iff.mpr continuous_id |>.continuousAt.tendsto.comp (by
    simpa only [interSamplingSum_def] using
      (tendsto_expected_interSampling_div_iff E_S L).mpr h)).liminf_eq

/-- Shifted geometric PMF `(1 - ε) * ε ^ m` on `{1, 2, ...}` for `m + 1` transmission attempts. -/
def geomTrialProb (ε : ℝ) (m : ℕ) : ℝ := (1 - ε) * ε ^ m

/-- Unfolding lemma for `geomTrialProb`. -/
theorem geomTrialProb_def (ε : ℝ) (m : ℕ) : geomTrialProb ε m = (1 - ε) * ε ^ m := by rfl

/-- Nonnegativity of `geomTrialProb ε m` for `ε ∈ [0, 1]`. -/
theorem geomTrialProb_nonneg {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (m : ℕ) :
    0 ≤ geomTrialProb ε m := mul_nonneg (sub_nonneg.mpr hε₁) (pow_nonneg hε₀ m)

/-- The geometric trial PMF sums to `1` for `0 ≤ ε < 1`. -/
theorem hasSum_geomTrialProb {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    HasSum (geomTrialProb ε) 1 := by
  rw [funext (geomTrialProb_def ε)]
  convert (hasSum_geometric_of_lt_one hε₀ hε₁).mul_left (1 - ε)
  exact (mul_inv_cancel₀ (sub_ne_zero.mpr hε₁.ne')).symm

/-- Normalization `∑' m, geomTrialProb ε m = 1` for `0 ≤ ε < 1`. -/
theorem tsum_geomTrialProb {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    ∑' m : ℕ, geomTrialProb ε m = 1 := (hasSum_geomTrialProb hε₀ hε₁).tsum_eq

/-- First-moment `HasSum` for geometric trial counts: `∑ (m + 1)(1 - ε)ε^m = 1 / (1 - ε)`. -/
theorem hasSum_trials_mul_geomTrialProb {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    HasSum (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * geomTrialProb ε m) (1 / (1 - ε)) := by
  have hnorm : ‖ε‖ < 1 := by rwa [Real.norm_of_nonneg hε₀]
  have h1 : 1 - ε ≠ 0 := sub_ne_zero.mpr hε₁.ne'
  convert (hasSum_choose_mul_geometric_of_norm_lt_one 1 hnorm).mul_left (1 - ε) using 1
  · ext m; simp only [Nat.choose_one_right, geomTrialProb_def]; ring
  · field_simp [h1]

/-- Expected number of attempts per successful sample:
$\mathbb{E}[M^{[k]}] = 1 / (1 - \epsilon)$. -/
theorem tsum_trials_mul_geomTrialProb {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * geomTrialProb ε m = 1 / (1 - ε) :=
  (hasSum_trials_mul_geomTrialProb hε₀ hε₁).tsum_eq

/-- Wald's identity for a single process stage over geometrically distributed trial counts:
$\mathbb{E}[\sum_{m=1}^{M^{[k]}} Y^{[k]}(m)] = \frac{1}{1 - \epsilon} \mathbb{E}[Y^{[k]}]$. -/
theorem wald_service_time_identity {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (E_Y : ℝ) :
    (∑' m : ℕ, geomTrialProb ε m * (∑ _j ∈ Finset.range (m + 1), E_Y)) =
      (1 / (1 - ε)) * E_Y := by
  convert ((hasSum_trials_mul_geomTrialProb hε₀ hε₁).mul_right E_Y).tsum_eq using 1
  congr 1; ext m; simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- Multi-process Wald identity for expected epoch duration across all `K` processes. -/
theorem wald_epoch_duration_identity {K : ℕ} {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (E_W : ℝ) (E_Y : Fin K → ℝ) :
    E_W + ∑ k : Fin K, (∑' m : ℕ, geomTrialProb ε m * (∑ _j ∈ Finset.range (m + 1), E_Y k)) =
      E_W + (1 / (1 - ε)) * ∑ k : Fin K, E_Y k := by
  simp_rw [wald_service_time_identity hε₀ hε₁, ← Finset.mul_sum]

private lemma sum_range_eq_sum_range_ite {k N : ℕ} (hk : k ≤ N) (g : ℕ → ℝ) :
    ∑ m ∈ Finset.range k, g m = ∑ m ∈ Finset.range N, (if m < k then g m else 0) := by
  rw [← Finset.sum_filter]; congr 1; ext m; simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h ↦ ⟨lt_of_lt_of_le h hk, h⟩, fun h ↦ h.2⟩

private lemma sum_range_eq_sum_range_indicator_mul {Ω : Type*} {M : Ω → ℕ} {N : ℕ}
    (hM_le : ∀ ω, M ω ≤ N) (Y : ℕ → Ω → ℝ) (ω : Ω) :
    ∑ m ∈ Finset.range (M ω), Y m ω =
      ∑ m ∈ Finset.range N, Set.indicator {ω | m < M ω} (fun _ ↦ (1 : ℝ)) ω * Y m ω := by
  rw [sum_range_eq_sum_range_ite (hM_le ω)]
  exact Finset.sum_congr rfl fun m _ ↦ by by_cases hm : m < M ω <;> simp [hm]

private lemma ofReal_sum_range_of_nonneg (n : ℕ) {f : ℕ → ℝ} (hf : ∀ m, 0 ≤ f m) :
    ENNReal.ofReal (∑ m ∈ Finset.range n, f m) = ∑ m ∈ Finset.range n, ENNReal.ofReal (f m) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ,
      ENNReal.ofReal_add (Finset.sum_nonneg fun m _ ↦ hf m) (hf k), ih]

/-- Integrability of a bounded random sum $\sum_{m < M} Y_m$ under stopping-time independence of
$\{m < M\}$ and $Y_m$. -/
theorem integrable_sum_range_of_indepFun_nat_of_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ} {M : Ω → ℕ} (hM_meas : Measurable M)
    (hM_le : ∀ ω, M ω ≤ N) {Y : ℕ → Ω → ℝ} (hY_int : ∀ m < N, Integrable (Y m) P)
    (hindep : ∀ m < N, IndepFun (Set.indicator {ω | m < M ω} (fun _ ↦ (1 : ℝ))) (Y m) P) :
    Integrable (fun ω ↦ ∑ m ∈ Finset.range (M ω), Y m ω) P := by
  simp_rw [sum_range_eq_sum_range_indicator_mul hM_le]
  exact integrable_finsetSum (Finset.range N) fun m hm ↦
    (hindep m (Finset.mem_range.mp hm)).integrable_mul
      ((integrable_const (1 : ℝ)).indicator (measurableSet_lt measurable_const hM_meas))
      (hY_int m (Finset.mem_range.mp hm))

/-- Bounded probabilistic Wald identity: for a bounded random count $M \le N$ such that each event
$\{m < M\}$ is independent of $Y_m$,
$\mathbb{E}[\sum_{m < M} Y_m] = \mathbb{E}[M] \cdot E_Y$. -/
theorem integral_sum_range_of_indepFun_nat_of_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ} {M : Ω → ℕ} (hM_meas : Measurable M)
    (hM_le : ∀ ω, M ω ≤ N) {Y : ℕ → Ω → ℝ} {E_Y : ℝ} (hY_int : ∀ m < N, Integrable (Y m) P)
    (hY_mean : ∀ m < N, ∫ ω, Y m ω ∂P = E_Y)
    (hindep : ∀ m < N, IndepFun (Set.indicator {ω | m < M ω} (fun _ ↦ (1 : ℝ))) (Y m) P) :
    ∫ ω, (∑ m ∈ Finset.range (M ω), Y m ω) ∂P = (∫ ω, (M ω : ℝ) ∂P) * E_Y := by
  have hind_int : ∀ m, Integrable (Set.indicator {ω | m < M ω} (fun _ ↦ (1 : ℝ))) P := fun m ↦
    (integrable_const (1 : ℝ)).indicator (measurableSet_lt measurable_const hM_meas)
  have hM_sum : (fun ω ↦ (M ω : ℝ)) =
      fun ω ↦ ∑ m ∈ Finset.range N, Set.indicator {ω | m < M ω} (fun _ ↦ (1 : ℝ)) ω := by
    ext ω; simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] using
      sum_range_eq_sum_range_indicator_mul hM_le (fun _ _ ↦ (1 : ℝ)) ω
  simp_rw [sum_range_eq_sum_range_indicator_mul hM_le]
  rw [integral_finsetSum (Finset.range N) fun m hm ↦
    (show Integrable (fun ω ↦ Set.indicator {ω | m < M ω} (fun _ ↦ (1 : ℝ)) ω * Y m ω) P from
      (hindep m (Finset.mem_range.mp hm)).integrable_mul
        (hind_int m) (hY_int m (Finset.mem_range.mp hm)))]
  rw [Finset.sum_congr rfl fun m hm ↦ by
      have hm' := Finset.mem_range.mp hm
      rw [(hindep m hm').integral_fun_mul_eq_mul_integral
        (hind_int m).aestronglyMeasurable (hY_int m hm').aestronglyMeasurable, hY_mean m hm'],
    ← Finset.sum_mul, ← integral_finsetSum (Finset.range N) fun m _ ↦ hind_int m, ← hM_sum]

private lemma integrable_indicator_mul_nat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M : Ω → ℕ} (hM_meas : Measurable M) {Y : ℕ → Ω → ℝ}
    (hY_int : ∀ m, Integrable (Y m) P)
    (hindep : ∀ m, IndepFun (Set.indicator {ω | m < M ω} (fun _ ↦ (1 : ℝ))) (Y m) P) (m : ℕ) :
    Integrable (Set.indicator {ω | m < M ω} (Y m)) P := by
  rw [show Set.indicator {ω | m < M ω} (Y m) = Set.indicator {ω | m < M ω} (fun _ ↦ (1 : ℝ)) *
      Y m by ext ω; by_cases hm : m < M ω <;> simp [hm]]
  exact (hindep m).integrable_mul
    ((integrable_const (1 : ℝ)).indicator (measurableSet_lt measurable_const hM_meas)) (hY_int m)

private lemma tsum_measureReal_lt_nat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M : Ω → ℕ} (hM_meas : Measurable M)
    (hM_int : Integrable (fun ω ↦ (M ω : ℝ)) P) :
    Summable (fun m : ℕ ↦ P.real {ω | m < M ω}) ∧
      ∑' m : ℕ, P.real {ω | m < M ω} = ∫ ω, (M ω : ℝ) ∂P := by
  have hm_set : ∀ m, MeasurableSet {ω | m < M ω} :=
    fun m ↦ measurableSet_lt measurable_const hM_meas
  have htsum_enn_pt : ∀ ω, (∑' m, Set.indicator {ω | m < M ω} (1 : Ω → ENNReal) ω) =
      ENNReal.ofReal (M ω : ℝ) := fun ω ↦ by
    rw [tsum_eq_sum (s := Finset.range (M ω)) fun m hm ↦ by
        rw [Finset.mem_range] at hm; simp [hm], ENNReal.ofReal_natCast]
    exact (Finset.sum_congr rfl fun m hm ↦ by
      rw [Finset.mem_range] at hm; simp [hm] :
      _ = ∑ _m ∈ Finset.range (M ω), (1 : ENNReal)).trans (by simp)
  have htsum_enn : (∑' m, P {ω | m < M ω}) = ENNReal.ofReal (∫ ω, (M ω : ℝ) ∂P) := calc
    ∑' m, P {ω | m < M ω} = ∑' m, ∫⁻ ω, Set.indicator {ω | m < M ω} (1 : Ω → ENNReal) ω ∂P :=
        tsum_congr fun m ↦ (lintegral_indicator_one (hm_set m)).symm
    _ = ∫⁻ ω, (∑' m, Set.indicator {ω | m < M ω} (1 : Ω → ENNReal) ω) ∂P :=
        (lintegral_tsum fun m ↦ (measurable_const.indicator (hm_set m)).aemeasurable).symm
    _ = ∫⁻ ω, ENNReal.ofReal (M ω : ℝ) ∂P := lintegral_congr htsum_enn_pt
    _ = ENNReal.ofReal (∫ ω, (M ω : ℝ) ∂P) := (ofReal_integral_eq_lintegral_ofReal hM_int
        (Filter.Eventually.of_forall fun ω ↦ Nat.cast_nonneg (M ω))).symm
  refine ⟨by simpa only [Measure.real_def] using
      ENNReal.summable_toReal (htsum_enn ▸ ENNReal.ofReal_ne_top), ?_⟩
  simp only [Measure.real_def]
  rw [← ENNReal.tsum_toReal_eq (fun m ↦ measure_ne_top P _), htsum_enn]
  exact ENNReal.toReal_ofReal (integral_nonneg fun ω ↦ Nat.cast_nonneg (M ω))

private lemma integral_indicator_mul_nat_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M : Ω → ℕ} (hM_meas : Measurable M) {Y : ℕ → Ω → ℝ} {E_Y : ℝ}
    (hY_int : ∀ m, Integrable (Y m) P) (hY_mean : ∀ m, ∫ ω, Y m ω ∂P = E_Y)
    (hindep : ∀ m, IndepFun (Set.indicator {ω | m < M ω} (fun _ ↦ (1 : ℝ))) (Y m) P) (m : ℕ) :
    ∫ ω, Set.indicator {ω | m < M ω} (Y m) ω ∂P = P.real {ω | m < M ω} * E_Y := by
  have hm_set : MeasurableSet {ω | m < M ω} := measurableSet_lt measurable_const hM_meas
  have hind_one :
      ∫ ω, Set.indicator {ω | m < M ω} (fun _ ↦ (1 : ℝ)) ω ∂P = P.real {ω | m < M ω} :=
    integral_indicator_one (μ := P) hm_set
  rw [show Set.indicator {ω | m < M ω} (Y m) =
      fun ω ↦ Set.indicator {ω | m < M ω} (fun _ ↦ (1 : ℝ)) ω * Y m ω by
      ext ω; by_cases hm : m < M ω <;> simp [hm],
    (hindep m).integral_fun_mul_eq_mul_integral
      ((integrable_const (1 : ℝ)).indicator hm_set).aestronglyMeasurable
      (hY_int m).aestronglyMeasurable, hind_one, hY_mean m]

private lemma tsum_lintegral_enorm_indicator_ne_top {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : Ω → ℕ} (hM_meas : Measurable M)
    (hM_int : Integrable (fun ω ↦ (M ω : ℝ)) P) {Y : ℕ → Ω → ℝ} {E_Y : ℝ}
    (hY_nonneg : ∀ m ω, 0 ≤ Y m ω) (hY_int : ∀ m, Integrable (Y m) P)
    (hY_mean : ∀ m, ∫ ω, Y m ω ∂P = E_Y)
    (hindep : ∀ m, IndepFun (Set.indicator {ω | m < M ω} (fun _ ↦ (1 : ℝ))) (Y m) P) :
    (∑' m : ℕ, ∫⁻ ω, ‖Set.indicator {ω | m < M ω} (Y m) ω‖ₑ ∂P) ≠ ⊤ := by
  have hf_int := integrable_indicator_mul_nat hM_meas hY_int hindep
  have hf_nonneg : ∀ m ω, 0 ≤ Set.indicator {ω | m < M ω} (Y m) ω := fun m ω ↦ by
    by_cases hm : m < M ω <;> simp [hm, hY_nonneg m ω]
  simp_rw [show ∀ m, ∫⁻ ω, ‖Set.indicator {ω | m < M ω} (Y m) ω‖ₑ ∂P =
      ENNReal.ofReal (∫ ω, Set.indicator {ω | m < M ω} (Y m) ω ∂P) from fun m ↦ by
    simp_rw [Real.eNorm_of_nonneg (hf_nonneg m _)]
    exact (ofReal_integral_eq_lintegral_ofReal (hf_int m)
      (Filter.Eventually.of_forall (hf_nonneg m))).symm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ integral_nonneg (hf_nonneg m)) (by
    simp_rw [integral_indicator_mul_nat_eq hM_meas hY_int hY_mean hindep]
    exact (tsum_measureReal_lt_nat hM_meas hM_int).1.mul_right E_Y)]
  exact ENNReal.ofReal_ne_top

private lemma tsum_indicator_eq_sum_range {Ω : Type*} (M : Ω → ℕ) (Y : ℕ → Ω → ℝ) (ω : Ω) :
    ∑ m ∈ Finset.range (M ω), Y m ω = ∑' m : ℕ, Set.indicator {ω | m < M ω} (Y m) ω := by
  symm; exact (tsum_eq_sum (s := Finset.range (M ω)) fun m hm ↦ by
    rw [Finset.mem_range] at hm; simp [hm]).trans
    (Finset.sum_congr rfl fun m hm ↦ by rw [Finset.mem_range] at hm; simp [hm])

/-- Integrability of a nonnegative random sum $\sum_{m < M} Y_m$ via monotone convergence /
Tonelli (`lintegral_tsum`) when $\mathbb{E}[M] < \infty$ and $\{m < M\}$ is independent of
$Y_m$. -/
theorem integrable_sum_range_of_indepFun_nat {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : Ω → ℕ} (hM_meas : Measurable M)
    (hM_int : Integrable (fun ω ↦ (M ω : ℝ)) P) {Y : ℕ → Ω → ℝ} {E_Y : ℝ}
    (hY_nonneg : ∀ m ω, 0 ≤ Y m ω) (hY_int : ∀ m, Integrable (Y m) P)
    (hY_mean : ∀ m, ∫ ω, Y m ω ∂P = E_Y)
    (hindep : ∀ m, IndepFun (Set.indicator {ω | m < M ω} (fun _ ↦ (1 : ℝ))) (Y m) P) :
    Integrable (fun ω ↦ ∑ m ∈ Finset.range (M ω), Y m ω) P := by
  have hf_int := integrable_indicator_mul_nat hM_meas hY_int hindep
  refine ⟨aestronglyMeasurable_of_tendsto_ae Filter.atTop
      (fun N ↦ (integrable_finsetSum (Finset.range N) fun m _ ↦ hf_int m).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ tendsto_atTop_of_eventually_const (i₀ := M ω)
        fun N hN ↦ by
          rw [sum_range_eq_sum_range_ite hN]
          exact Finset.sum_congr rfl fun m _ ↦ by by_cases hm : m < M ω <;> simp [hm]), ?_⟩
  rw [HasFiniteIntegral]
  simp_rw [show ∀ ω, ‖∑ m ∈ Finset.range (M ω), Y m ω‖ₑ =
      ∑' m : ℕ, ‖Set.indicator {ω | m < M ω} (Y m) ω‖ₑ from fun ω ↦ by
    rw [Real.eNorm_of_nonneg (Finset.sum_nonneg fun m _ ↦ hY_nonneg m ω),
      ofReal_sum_range_of_nonneg (M ω) (fun m ↦ hY_nonneg m ω),
      tsum_eq_sum (s := Finset.range (M ω)) fun m hm ↦ by rw [Finset.mem_range] at hm; simp [hm]]
    exact Finset.sum_congr rfl fun m hm ↦ by
      rw [Finset.mem_range] at hm; simp [hm, Real.eNorm_of_nonneg (hY_nonneg m ω)]]
  rw [lintegral_tsum (fun m ↦ (hf_int m).aestronglyMeasurable.aemeasurable.eNorm)]
  exact (tsum_lintegral_enorm_indicator_ne_top hM_meas hM_int hY_nonneg hY_int
    hY_mean hindep).lt_top

/-- General probabilistic Wald identity for nonnegative random sums: for a measurable integrable
random count `M : Ω → ℕ` and nonnegative integrable random variables `Y : ℕ → Ω → ℝ` with
common mean `E_Y` such that `{m < M}` is independent of `Y m` for every `m : ℕ`,
$\mathbb{E}[\sum_{m < M} Y_m] = \mathbb{E}[M] \cdot E_Y$. -/
theorem integral_sum_range_of_indepFun_nat {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : Ω → ℕ} (hM_meas : Measurable M)
    (hM_int : Integrable (fun ω ↦ (M ω : ℝ)) P) {Y : ℕ → Ω → ℝ} {E_Y : ℝ}
    (hY_nonneg : ∀ m ω, 0 ≤ Y m ω) (hY_int : ∀ m, Integrable (Y m) P)
    (hY_mean : ∀ m, ∫ ω, Y m ω ∂P = E_Y)
    (hindep : ∀ m, IndepFun (Set.indicator {ω | m < M ω} (fun _ ↦ (1 : ℝ))) (Y m) P) :
    ∫ ω, (∑ m ∈ Finset.range (M ω), Y m ω) ∂P = (∫ ω, (M ω : ℝ) ∂P) * E_Y := by
  have hP := tsum_measureReal_lt_nat hM_meas hM_int
  simp_rw [tsum_indicator_eq_sum_range M Y]
  rw [integral_tsum (fun m ↦ (integrable_indicator_mul_nat hM_meas hY_int hindep m
      ).aestronglyMeasurable)
    (tsum_lintegral_enorm_indicator_ne_top hM_meas hM_int hY_nonneg hY_int hY_mean hindep)]
  simp_rw [integral_indicator_mul_nat_eq hM_meas hY_int hY_mean hindep]
  rw [hP.1.tsum_mul_right E_Y, hP.2]

private lemma indepFun_indicator_of_indepFun_nat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → ℕ} {Y : Ω → ℝ} (hindep : IndepFun M Y P) (m : ℕ) :
    IndepFun (Set.indicator {ω | m < M ω} (fun _ ↦ (1 : ℝ))) Y P := by
  rw [show Set.indicator {ω | m < M ω} (fun _ ↦ (1 : ℝ)) =
      (Set.indicator {k : ℕ | m < k} fun _ ↦ (1 : ℝ)) ∘ M by
    ext ω; by_cases hm : m < M ω <;> simp [hm]]
  exact hindep.comp measurable_from_nat measurable_id

/-- Integrability of a nonnegative random sum $\sum_{m < M} Y_m$ when $M$ is independent of
every $Y_m$. -/
theorem integrable_sum_range_of_indep {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : Ω → ℕ} (hM_meas : Measurable M)
    (hM_int : Integrable (fun ω ↦ (M ω : ℝ)) P) {Y : ℕ → Ω → ℝ} {E_Y : ℝ}
    (hY_nonneg : ∀ m ω, 0 ≤ Y m ω) (hY_int : ∀ m, Integrable (Y m) P)
    (hY_mean : ∀ m, ∫ ω, Y m ω ∂P = E_Y) (hindep : ∀ m : ℕ, IndepFun M (Y m) P) :
    Integrable (fun ω ↦ ∑ m ∈ Finset.range (M ω), Y m ω) P :=
  integrable_sum_range_of_indepFun_nat hM_meas hM_int hY_nonneg hY_int hY_mean
    (fun m ↦ indepFun_indicator_of_indepFun_nat (hindep m) m)

/-- Probabilistic Wald identity when the random count $M$ is independent of each summand $Y_m$:
$\mathbb{E}[\sum_{m < M} Y_m] = \mathbb{E}[M] \cdot E_Y$. -/
theorem wald_identity_of_indep {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : Ω → ℕ} (hM_meas : Measurable M)
    (hM_int : Integrable (fun ω ↦ (M ω : ℝ)) P) {Y : ℕ → Ω → ℝ} {E_Y : ℝ}
    (hY_nonneg : ∀ m ω, 0 ≤ Y m ω) (hY_int : ∀ m, Integrable (Y m) P)
    (hY_mean : ∀ m, ∫ ω, Y m ω ∂P = E_Y) (hindep : ∀ m : ℕ, IndepFun M (Y m) P) :
    ∫ ω, (∑ m ∈ Finset.range (M ω), Y m ω) ∂P = (∫ ω, (M ω : ℝ) ∂P) * E_Y :=
  integral_sum_range_of_indepFun_nat hM_meas hM_int hY_nonneg hY_int hY_mean
    (fun m ↦ indepFun_indicator_of_indepFun_nat (hindep m) m)

/-- Probabilistic Wald identity for per-stage service times with
$\mathbb{E}[M] = 1 / (1 - \epsilon)$:
$\mathbb{E}[\sum_{m < M} Y_m] = \frac{1}{1 - \epsilon} E_Y$. -/
theorem wald_geom_service_time {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℝ} {M : Ω → ℕ} (hM_meas : Measurable M)
    (hM_int : Integrable (fun ω ↦ (M ω : ℝ)) P) (hM_mean : ∫ ω, (M ω : ℝ) ∂P = 1 / (1 - ε))
    {Y : ℕ → Ω → ℝ} {E_Y : ℝ} (hY_nonneg : ∀ m ω, 0 ≤ Y m ω) (hY_int : ∀ m, Integrable (Y m) P)
    (hY_mean : ∀ m, ∫ ω, Y m ω ∂P = E_Y)
    (hindep : ∀ m, IndepFun (Set.indicator {ω | m < M ω} (fun _ ↦ (1 : ℝ))) (Y m) P) :
    ∫ ω, (∑ m ∈ Finset.range (M ω), Y m ω) ∂P = (1 / (1 - ε)) * E_Y := by
  rw [integral_sum_range_of_indepFun_nat hM_meas hM_int hY_nonneg hY_int hY_mean hindep, hM_mean]

/-- Specialization of `wald_geom_service_time` when $M$ is independent of each $Y_m$. -/
theorem wald_geom_service_time_of_indep {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℝ} {M : Ω → ℕ} (hM_meas : Measurable M)
    (hM_int : Integrable (fun ω ↦ (M ω : ℝ)) P) (hM_mean : ∫ ω, (M ω : ℝ) ∂P = 1 / (1 - ε))
    {Y : ℕ → Ω → ℝ} {E_Y : ℝ} (hY_nonneg : ∀ m ω, 0 ≤ Y m ω) (hY_int : ∀ m, Integrable (Y m) P)
    (hY_mean : ∀ m, ∫ ω, Y m ω ∂P = E_Y) (hindep : ∀ m : ℕ, IndepFun M (Y m) P) :
    ∫ ω, (∑ m ∈ Finset.range (M ω), Y m ω) ∂P = (1 / (1 - ε)) * E_Y :=
  wald_geom_service_time hM_meas hM_int hM_mean hY_nonneg hY_int hY_mean
    (fun m ↦ indepFun_indicator_of_indepFun_nat (hindep m) m)

/-- Renewal Strong Law of Large Numbers (Eq. (19)): for i.i.d. integrable epoch attempt counts
`M : ℕ → Ω → ℝ` with `1 ≤ M i ω` and mean $\mathbb{E}[M_0] = 1 / (1 - \epsilon)$ (`ε < 1`), the
epoch-to-sample ratio `e n ω / n` of the renewal epoch index `e n ω` satisfying
$\sum_{i < e(n)} M_i \le n < \sum_{i \le e(n)} M_i$ converges almost surely to $1 - \epsilon$. -/
theorem ae_tendsto_renewalEpochRatio_of_slln {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : ℝ} (hε : ε < 1) {M : ℕ → Ω → ℝ} (hint : Integrable (M 0) P)
    (hindep : Pairwise (Function.onFun (· ⟂ᵢ[P] ·) M))
    (hident : ∀ i, IdentDistrib (M i) (M 0) P P) (hM_ge : ∀ i ω, 1 ≤ M i ω)
    (hmean : ∫ ω, M 0 ω ∂P = 1 / (1 - ε)) {e : ℕ → Ω → ℕ}
    (he_le : ∀ (n : ℕ) ω, ∑ i ∈ Finset.range (e n ω), M i ω ≤ (n : ℝ))
    (he_lt : ∀ (n : ℕ) ω, (n : ℝ) < ∑ i ∈ Finset.range (e n ω + 1), M i ω) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun n : ℕ ↦ (e n ω : ℝ) / (n : ℝ)) Filter.atTop (nhds (1 - ε)) := by
  filter_upwards [ProbabilityTheory.strong_law_ae M hint hindep hident] with ω hω
  rw [hmean] at hω
  have hω' : Filter.Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, M i ω) / (n : ℝ))
      Filter.atTop (nhds (1 / (1 - ε))) := by simpa only [smul_eq_mul, inv_mul_eq_div] using hω
  have hμ_pos : 0 < 1 / (1 - ε) := one_div_pos.mpr (sub_pos.mpr hε)
  have he_top : Filter.Tendsto (fun n : ℕ ↦ e n ω) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]; intro N
    obtain ⟨B, hB⟩ := exists_nat_gt (∑ i ∈ Finset.range (N + 1), M i ω)
    refine ⟨B, fun n hn ↦ by_contra fun hlt ↦ ?_⟩; push Not at hlt
    have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (show e n ω + 1 ≤ N + 1 by omega))
      fun i _ _ ↦ le_trans zero_le_one (hM_ge i ω)
    linarith [lt_trans (lt_of_lt_of_le (he_lt n ω) hsum_le) hB, (Nat.cast_le (α := ℝ)).mpr hn]
  have hratio_one : Filter.Tendsto
      (fun n : ℕ ↦ ((e n ω + 1 : ℕ) : ℝ) / (e n ω : ℝ)) Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ 1 + (1 : ℝ) / (e n ω : ℝ))
        Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add ((tendsto_sub_const_div_atTop 1).comp he_top)
    refine h1.congr' (he_top.eventually (eventually_ne_atTop 0) |>.mono fun n hn ↦ ?_)
    have hn' : (e n ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    push_cast; field_simp [hn']
  have hhigh : Filter.Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range (e n ω + 1), M i ω) / (e n ω : ℝ))
      Filter.atTop (nhds (1 / (1 - ε))) := by
    have hmul := (hω'.comp ((Filter.tendsto_add_atTop_nat 1).comp he_top)).mul hratio_one
    rw [mul_one] at hmul
    refine hmul.congr' (he_top.eventually (eventually_ne_atTop 0) |>.mono fun n _ ↦ ?_)
    dsimp [Function.comp_def]; field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)]
  have hinv_lim : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) / (e n ω : ℝ))
      Filter.atTop (nhds (1 / (1 - ε))) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (hω'.comp he_top) hhigh
      (Filter.Eventually.of_forall fun n ↦
        div_le_div_of_nonneg_right (he_le n ω) (Nat.cast_nonneg _))
      (Filter.Eventually.of_forall fun n ↦
        div_le_div_of_nonneg_right (he_lt n ω).le (Nat.cast_nonneg _))
  have hrecip := hinv_lim.inv₀ hμ_pos.ne'; rw [one_div, inv_inv] at hrecip
  refine hrecip.congr' ?_
  filter_upwards [eventually_ne_atTop 0, he_top.eventually (eventually_ne_atTop 0)] with n _ _
  exact inv_div (n : ℝ) (e n ω : ℝ)

private lemma renewalEpochIndex_le {Ω : Type*} {M : ℕ → Ω → ℕ} (hM_ge : ∀ i ω, 1 ≤ M i ω)
    {e : ℕ → Ω → ℕ} (he_le : ∀ n ω, ∑ i ∈ Finset.range (e n ω), M i ω ≤ n) (n : ℕ) (ω : Ω) :
    e n ω ≤ n := by
  calc e n ω = ∑ _i ∈ Finset.range (e n ω), 1 := by simp
    _ ≤ ∑ i ∈ Finset.range (e n ω), M i ω := Finset.sum_le_sum fun i _ ↦ hM_ge i ω
    _ ≤ n := he_le n ω

private lemma measurable_renewalEpochIndex {Ω : Type*} [MeasurableSpace Ω] {M : ℕ → Ω → ℕ}
    (hM_meas : ∀ i, Measurable (M i)) {e : ℕ → Ω → ℕ}
    (he_le : ∀ n ω, ∑ i ∈ Finset.range (e n ω), M i ω ≤ n)
    (he_lt : ∀ n ω, n < ∑ i ∈ Finset.range (e n ω + 1), M i ω) (n : ℕ) : Measurable (e n) := by
  refine measurable_to_countable' fun k ↦ ?_
  rw [show e n ⁻¹' {k} =
      {ω | ∑ i ∈ Finset.range k, M i ω ≤ n} ∩ {ω | n < ∑ i ∈ Finset.range (k + 1), M i ω} by
    ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
      Set.mem_ofPred_eq]
    refine ⟨by rintro rfl; exact ⟨he_le n ω, he_lt n ω⟩, fun ⟨_, _⟩ ↦ by_contra fun hne ↦ ?_⟩
    rcases Nat.lt_trichotomy (e n ω) k with hlt | heq | hgt
    · have := he_lt n ω; have := Finset.sum_le_sum_of_subset (f := fun i ↦ M i ω)
        (Finset.range_mono (Nat.lt_iff_add_one_le.mp hlt)); omega
    · exact hne heq
    · have := he_le n ω; have := Finset.sum_le_sum_of_subset (f := fun i ↦ M i ω)
        (Finset.range_mono (Nat.lt_iff_add_one_le.mp hgt)); omega]
  exact (measurableSet_le (Finset.measurable_sum (Finset.range k) fun i _ ↦ hM_meas i)
    measurable_const).inter (measurableSet_lt measurable_const
      (Finset.measurable_sum (Finset.range (k + 1)) fun i _ ↦ hM_meas i))

private lemma set_lt_succ_renewalEpochIndex_eq {Ω : Type*} {M : ℕ → Ω → ℕ} {e : ℕ → Ω → ℕ}
    (he_le : ∀ n ω, ∑ i ∈ Finset.range (e n ω), M i ω ≤ n)
    (he_lt : ∀ n ω, n < ∑ i ∈ Finset.range (e n ω + 1), M i ω) (r n : ℕ) :
    {ω | r < e n ω + 1} = {ω | ∑ i ∈ Finset.range r, M i ω ≤ n} := by
  ext ω; simp only [Set.mem_ofPred_eq]
  refine ⟨fun hr ↦ le_trans (Finset.sum_le_sum_of_subset
    (Finset.range_mono (Nat.lt_succ_iff.mp hr))) (he_le n ω), fun _ ↦ by_contra fun hlt ↦ ?_⟩
  push Not at hlt; have := he_lt n ω
  have := Finset.sum_le_sum_of_subset (f := fun i ↦ M i ω) (Finset.range_mono hlt); omega

private lemma integrable_max_sub_const_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX_nonneg : ∀ ω, 0 ≤ X ω) (hX_int : Integrable X P) (c : ℕ) :
    Integrable (fun ω ↦ max (X ω - (c : ℝ)) 0) P :=
  hX_int.mono' (((continuous_id.sub continuous_const).max continuous_const
      ).comp_aestronglyMeasurable hX_int.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (le_max_right _ 0)]
      exact max_le (sub_le_self _ (Nat.cast_nonneg c)) (hX_nonneg ω))

private lemma integrable_renewal_boundary {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : ℕ → Ω → ℕ} (hM_ge : ∀ i ω, 1 ≤ M i ω) {Γ : ℕ → Ω → ℝ} (hΓ_int : Integrable (Γ 0) P)
    (hΓ_ident : ∀ i, IdentDistrib (Γ i) (Γ 0) P P) {e : ℕ → Ω → ℕ}
    (he_meas : ∀ n, Measurable (e n)) (he_le : ∀ n ω, ∑ i ∈ Finset.range (e n ω), M i ω ≤ n)
    (n : ℕ) : Integrable (fun ω ↦ Γ (e n ω) ω) P := by
  rw [show (fun ω ↦ Γ (e n ω) ω) =
      fun ω ↦ ∑ i ∈ Finset.range (n + 1), Set.indicator {ω | e n ω = i} (Γ i) ω by
    ext ω; symm; rw [Finset.sum_eq_single (e n ω) (fun i _ hi ↦ by simp [hi.symm])
      fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr
        (Nat.lt_succ_of_le (renewalEpochIndex_le hM_ge he_le n ω))))]; simp]
  exact integrable_finsetSum (Finset.range (n + 1)) fun i _ ↦
    ((hΓ_ident i).symm.integrable_snd hΓ_int).indicator (he_meas n (measurableSet_singleton i))

private lemma tendsto_renewal_boundary_div_atTop {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ → Ω → ℕ} (hM_ge : ∀ i ω, 1 ≤ M i ω)
    {Γ : ℕ → Ω → ℝ} (hΓ_nonneg : ∀ i ω, 0 ≤ Γ i ω) (hΓ_int : Integrable (Γ 0) P)
    (hΓ_ident : ∀ i, IdentDistrib (Γ i) (Γ 0) P P) {e : ℕ → Ω → ℕ}
    (he_meas : ∀ n, Measurable (e n)) (he_le : ∀ n ω, ∑ i ∈ Finset.range (e n ω), M i ω ≤ n) :
    Filter.Tendsto (fun n : ℕ ↦ (∫ ω, Γ (e n ω) ω ∂P) / (n : ℝ)) Filter.atTop (nhds 0) := by
  have hΓ_int_all : ∀ i, Integrable (Γ i) P := fun i ↦ (hΓ_ident i).symm.integrable_snd hΓ_int
  have hB_int := integrable_renewal_boundary hM_ge hΓ_int hΓ_ident he_meas he_le
  let tail : ℕ → Ω → ℝ := fun k ω ↦ max (Γ 0 ω - (k : ℝ)) 0
  have htail_tendsto : Filter.Tendsto (fun k : ℕ ↦ ∫ ω, tail k ω ∂P) Filter.atTop (nhds 0) := by
    simpa only [integral_zero] using MeasureTheory.tendsto_integral_of_dominated_convergence
      (μ := P) (F := tail) (f := fun _ ↦ (0 : ℝ)) (bound := Γ 0)
      (fun k ↦ (integrable_max_sub_const_zero (hΓ_nonneg 0) hΓ_int k).aestronglyMeasurable)
      hΓ_int (fun k ↦ Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (le_max_right _ 0)]
        exact max_le (sub_le_self _ (Nat.cast_nonneg k)) (hΓ_nonneg 0 ω))
      (Filter.Eventually.of_forall fun ω ↦ by
        obtain ⟨K₀, hK₀⟩ := exists_nat_ge (Γ 0 ω)
        exact tendsto_atTop_of_eventually_const (i₀ := K₀) fun k hk ↦
          max_eq_right (sub_nonpos.mpr (le_trans hK₀ (Nat.cast_le.mpr hk))))
  rw [Metric.tendsto_atTop]; intro δ hδ
  obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.mp htail_tendsto) (δ / 4) (by positivity)
  have hk_lt : ∫ ω, tail k ω ∂P < δ / 4 :=
    lt_of_le_of_lt (le_abs_self _) (by simpa [Real.dist_eq] using hk k le_rfl)
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp (tendsto_sub_const_div_atTop (k : ℝ)))
    (δ / 2) (by positivity)
  refine ⟨max N₀ 1, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (le_trans (le_max_right _ _) hn)
  have hkn : (k : ℝ) / (n : ℝ) < δ / 2 := by
    simpa [Real.dist_eq] using hN₀ n (le_trans (le_max_left _ _) hn)
  have hterm_int : ∀ i, Integrable (fun ω ↦ max (Γ i ω - (k : ℝ)) 0) P :=
    fun i ↦ integrable_max_sub_const_zero (hΓ_nonneg i) (hΓ_int_all i) k
  have hterm_eq : ∀ i, ∫ ω, max (Γ i ω - (k : ℝ)) 0 ∂P = ∫ ω, tail k ω ∂P := fun i ↦
    ((hΓ_ident i).comp ((continuous_id.sub continuous_const).max continuous_const).measurable
      ).integral_eq
  have hsum_int : Integrable
      (fun ω ↦ ∑ i ∈ Finset.range (n + 1), max (Γ i ω - (k : ℝ)) 0) P :=
    integrable_finsetSum (Finset.range (n + 1)) fun i _ ↦ hterm_int i
  have h_rhs_int : Integrable
      (fun ω ↦ (k : ℝ) + ∑ i ∈ Finset.range (n + 1), max (Γ i ω - (k : ℝ)) 0) P :=
    (integrable_const (k : ℝ)).add hsum_int
  have hB_int_le :
      ∫ ω, Γ (e n ω) ω ∂P ≤ (k : ℝ) + ((n + 1 : ℕ) : ℝ) * ∫ ω, tail k ω ∂P := by
    refine le_trans (integral_mono (hB_int n) h_rhs_int fun ω ↦ ?_) ?_
    · have hsingle := Finset.single_le_sum (f := fun i ↦ max (Γ i ω - (k : ℝ)) 0)
        (fun i _ ↦ le_max_right _ 0)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (renewalEpochIndex_le hM_ge he_le n ω)))
      linarith [le_max_left (Γ (e n ω) ω - (k : ℝ)) 0]
    · rw [integral_add (integrable_const (k : ℝ)) hsum_int, integral_const, probReal_univ,
        one_smul, integral_finsetSum (Finset.range (n + 1)) fun i _ ↦ hterm_int i]
      simp_rw [hterm_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; rfl
  have hdiv_le : (∫ ω, Γ (e n ω) ω ∂P) / (n : ℝ) ≤
      (k : ℝ) / (n : ℝ) + (((n + 1 : ℕ) : ℝ) / (n : ℝ)) * ∫ ω, tail k ω ∂P := by
    rw [← mul_div_right_comm, ← add_div]; exact div_le_div_of_nonneg_right hB_int_le hn_pos.le
  have hratio_le_two : ((n + 1 : ℕ) : ℝ) / (n : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hn_pos]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (le_trans (le_max_right _ _) hn)
    push_cast; linarith
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (div_nonneg (integral_nonneg fun ω ↦ hΓ_nonneg _ ω) hn_pos.le)]
  nlinarith [integral_nonneg (μ := P) fun ω ↦ le_max_right (Γ 0 ω - (k : ℝ)) 0]

/-- Integrability of a renewal-sandwiched sampling timestamp `S n`. -/
theorem integrable_of_renewal_sandwich {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : ℕ → Ω → ℕ} (hM_ge : ∀ i ω, 1 ≤ M i ω) {Γ : ℕ → Ω → ℝ} (hΓ_nonneg : ∀ i ω, 0 ≤ Γ i ω)
    (hΓ_int : Integrable (Γ 0) P) (hΓ_ident : ∀ i, IdentDistrib (Γ i) (Γ 0) P P)
    {e : ℕ → Ω → ℕ} (he_le : ∀ n ω, ∑ i ∈ Finset.range (e n ω), M i ω ≤ n)
    {S : ℕ → Ω → ℝ} (hS_meas : ∀ n, AEStronglyMeasurable (S n) P)
    (hS_ge : ∀ n ω, ∑ i ∈ Finset.range (e n ω), Γ i ω ≤ S n ω)
    (hS_le : ∀ n ω, S n ω ≤ ∑ i ∈ Finset.range (e n ω + 1), Γ i ω) (n : ℕ) :
    Integrable (S n) P := by
  refine (integrable_finsetSum (Finset.range (n + 1)) fun i _ ↦
      (hΓ_ident i).symm.integrable_snd hΓ_int).mono'
    (hS_meas n) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (le_trans (Finset.sum_nonneg fun i _ ↦ hΓ_nonneg i ω) (hS_ge n ω))]
  exact le_trans (hS_le n ω) (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.succ_le_succ (renewalEpochIndex_le hM_ge he_le n ω)))
    fun i _ _ ↦ hΓ_nonneg i ω)

/-- Genuine stochastic renewal sampling-rate limit (Eqs. (17)–(21)) proved without any bridge
limit hypothesis via `ae_tendsto_renewalEpochRatio_of_slln`, dominated convergence, and the
bounded probabilistic Wald identity on the stopping time `e n + 1`. -/
theorem tendsto_expected_samplingTime_div_of_renewal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℝ} (hε : ε < 1) {M : ℕ → Ω → ℕ}
    (hM_ge : ∀ i ω, 1 ≤ M i ω) (hM_meas : ∀ i, Measurable (M i))
    (hM_int : Integrable (fun ω ↦ (M 0 ω : ℝ)) P)
    (hM_indep : Pairwise (Function.onFun (· ⟂ᵢ[P] ·) M))
    (hM_ident : ∀ i, IdentDistrib (M i) (M 0) P P) (hM_mean : ∫ ω, (M 0 ω : ℝ) ∂P = 1 / (1 - ε))
    {Γ : ℕ → Ω → ℝ} (hΓ_nonneg : ∀ i ω, 0 ≤ Γ i ω) (hΓ_int : Integrable (Γ 0) P)
    (hΓ_ident : ∀ i, IdentDistrib (Γ i) (Γ 0) P P)
    (hnonant : ∀ r : ℕ, IndepFun (fun ω ↦ ∑ i ∈ Finset.range r, M i ω) (Γ r) P)
    {e : ℕ → Ω → ℕ} (he_le : ∀ n ω, ∑ i ∈ Finset.range (e n ω), M i ω ≤ n)
    (he_lt : ∀ n ω, n < ∑ i ∈ Finset.range (e n ω + 1), M i ω) {S : ℕ → Ω → ℝ}
    (hS_meas : ∀ n, AEStronglyMeasurable (S n) P)
    (hS_ge : ∀ n ω, ∑ i ∈ Finset.range (e n ω), Γ i ω ≤ S n ω)
    (hS_le : ∀ n ω, S n ω ≤ ∑ i ∈ Finset.range (e n ω + 1), Γ i ω) :
    Filter.Tendsto (fun n : ℕ ↦ (∫ ω, S n ω ∂P) / (n : ℝ)) Filter.atTop
      (nhds ((1 - ε) * ∫ ω, Γ 0 ω ∂P)) := by
  have he_meas := measurable_renewalEpochIndex hM_meas he_le he_lt
  have hΓ_int_all : ∀ i, Integrable (Γ i) P := fun i ↦ (hΓ_ident i).symm.integrable_snd hΓ_int
  have he_ratio_ae := ae_tendsto_renewalEpochRatio_of_slln hε (M := fun i ω ↦ (M i ω : ℝ)) hM_int
    (fun _ _ hij ↦ (hM_indep hij).comp measurable_from_nat measurable_from_nat)
    (fun i ↦ (hM_ident i).comp measurable_from_nat) (fun i ω ↦ Nat.one_le_cast.mpr (hM_ge i ω))
    hM_mean (fun n ω ↦ by exact_mod_cast he_le n ω) (fun n ω ↦ by exact_mod_cast he_lt n ω)
  have he_ratio_exp : Filter.Tendsto (fun n : ℕ ↦ (∫ ω, (e n ω : ℝ) ∂P) / (n : ℝ))
      Filter.atTop (nhds (1 - ε)) := by
    simpa only [integral_const, probReal_univ, one_smul, integral_div] using
      MeasureTheory.tendsto_integral_of_dominated_convergence (μ := P)
        (F := fun n ω ↦ (e n ω : ℝ) / (n : ℝ)) (f := fun _ ↦ 1 - ε)
        (bound := fun _ ↦ (1 : ℝ))
        (fun n ↦ ((measurable_from_nat.comp (he_meas n)).div_const _).aestronglyMeasurable)
        (integrable_const 1) (fun n ↦ Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (by positivity)]
          rcases eq_or_ne n 0 with rfl | hn
          · simp
          · exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).mpr
              (Nat.cast_le.mpr (renewalEpochIndex_le hM_ge he_le n ω))) he_ratio_ae
  let U : ℕ → Ω → ℝ := fun n ω ↦ ∑ i ∈ Finset.range (e n ω + 1), Γ i ω
  have hU_indep : ∀ n r,
      IndepFun (Set.indicator {ω | r < e n ω + 1} (fun _ ↦ (1 : ℝ))) (Γ r) P := fun n r ↦ by
    rw [show Set.indicator {ω | r < e n ω + 1} (fun _ ↦ (1 : ℝ)) =
        Set.indicator {k : ℕ | k ≤ n} (fun _ ↦ (1 : ℝ)) ∘
          (fun ω ↦ ∑ i ∈ Finset.range r, M i ω) by
      rw [set_lt_succ_renewalEpochIndex_eq he_le he_lt r n]
      ext ω; by_cases hsum : ∑ i ∈ Finset.range r, M i ω ≤ n <;> simp [hsum]]
    exact (hnonant r).comp measurable_from_nat measurable_id
  have hU_int : ∀ n, Integrable (U n) P := fun n ↦
    integrable_sum_range_of_indepFun_nat_of_le (P := P) (N := n + 1) ((he_meas n).add_const 1)
      (fun ω ↦ Nat.succ_le_succ (renewalEpochIndex_le hM_ge he_le n ω))
      (fun m _ ↦ hΓ_int_all m) (fun m _ ↦ hU_indep n m)
  have hU_integral : ∀ n,
      ∫ ω, U n ω ∂P = ((∫ ω, (e n ω : ℝ) ∂P) + 1) * ∫ ω, Γ 0 ω ∂P := fun n ↦ by
    have hwald := integral_sum_range_of_indepFun_nat_of_le (P := P) (N := n + 1)
      ((he_meas n).add_const 1) (fun ω ↦ Nat.succ_le_succ (renewalEpochIndex_le hM_ge he_le n ω))
      (fun m _ ↦ hΓ_int_all m) (fun m _ ↦ (hΓ_ident m).integral_eq) (fun m _ ↦ hU_indep n m)
    have he_int : Integrable (fun ω ↦ (e n ω : ℝ)) P := (integrable_const (n : ℝ)).mono'
      (measurable_from_nat.comp (he_meas n)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact Nat.cast_le.mpr (renewalEpochIndex_le hM_ge he_le n ω))
    rw [hwald]; simp_rw [Nat.cast_add, Nat.cast_one]
    rw [integral_add he_int (integrable_const 1), integral_const, probReal_univ, one_smul]
  have hU_tendsto : Filter.Tendsto (fun n : ℕ ↦ (∫ ω, U n ω ∂P) / (n : ℝ)) Filter.atTop
      (nhds ((1 - ε) * ∫ ω, Γ 0 ω ∂P)) := by
    have h1 := he_ratio_exp.add (tendsto_sub_const_div_atTop 1); rw [add_zero] at h1
    exact (h1.mul_const _).congr fun n ↦ by rw [hU_integral n, ← add_div, mul_div_right_comm]
  have hB_int := integrable_renewal_boundary hM_ge hΓ_int hΓ_ident he_meas he_le
  have hS_int := integrable_of_renewal_sandwich hM_ge hΓ_nonneg hΓ_int hΓ_ident he_le
    hS_meas hS_ge hS_le
  let L : ℕ → Ω → ℝ := fun n ω ↦ ∑ i ∈ Finset.range (e n ω), Γ i ω
  have hL_eq : ∀ n, L n = fun ω ↦ U n ω - Γ (e n ω) ω :=
    fun n ↦ funext fun ω ↦ by dsimp [L, U]; rw [Finset.sum_range_succ, add_sub_cancel_right]
  have hL_tendsto : Filter.Tendsto (fun n : ℕ ↦ (∫ ω, L n ω ∂P) / (n : ℝ)) Filter.atTop
      (nhds ((1 - ε) * ∫ ω, Γ 0 ω ∂P)) := by
    rw [show (fun n : ℕ ↦ (∫ ω, L n ω ∂P) / (n : ℝ)) =
        fun n : ℕ ↦ (∫ ω, U n ω ∂P) / (n : ℝ) - (∫ ω, Γ (e n ω) ω ∂P) / (n : ℝ) by
      ext n; simp_rw [hL_eq n]; rw [integral_sub (hU_int n) (hB_int n), sub_div],
      ← sub_zero ((1 - ε) * ∫ ω, Γ 0 ω ∂P)]
    exact hU_tendsto.sub
      (tendsto_renewal_boundary_div_atTop hM_ge hΓ_nonneg hΓ_int hΓ_ident he_meas he_le)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hL_tendsto hU_tendsto
    (fun n ↦ div_le_div_of_nonneg_right
      (integral_mono (by rw [hL_eq n]; exact (hU_int n).sub (hB_int n)) (hS_int n) (hS_ge n))
      (Nat.cast_nonneg n))
    (fun n ↦ div_le_div_of_nonneg_right
      (integral_mono (hS_int n) (hU_int n) (hS_le n)) (Nat.cast_nonneg n))

/-- Asymptotic reduction of the average inter-sampling time via SLLN and Wald's identity
(Eqs. (19)–(21)). -/
theorem tendsto_sampling_constraint_slln_wald {K : ℕ} {ε E_W : ℝ} (hε : ε < 1)
    (E_Y : Fin K → ℝ) {e Δ : ℕ → ℝ}
    (he_ratio : Filter.Tendsto (fun n : ℕ ↦ e n / (n : ℝ)) Filter.atTop (nhds (1 - ε)))
    (he_pred : Filter.Tendsto (fun n : ℕ ↦ (e n - 1) / e n) Filter.atTop (nhds 1))
    (hΔ : Filter.Tendsto (fun n : ℕ ↦ Δ n / e n) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n : ℕ ↦ (e n / (n : ℝ)) *
        (((e n - 1) * (E_W + (1 / (1 - ε)) * ∑ k : Fin K, E_Y k) + Δ n) / e n))
      Filter.atTop (nhds ((1 - ε) * E_W + ∑ k : Fin K, E_Y k)) := by
  have h1 : 1 - ε ≠ 0 := sub_ne_zero.mpr hε.ne'
  let C : ℝ := E_W + (1 / (1 - ε)) * ∑ k : Fin K, E_Y k
  have h_inner : Filter.Tendsto
      (fun n : ℕ ↦ ((e n - 1) * C + Δ n) / e n) Filter.atTop (nhds C) := by
    rw [show (fun n : ℕ ↦ ((e n - 1) * C + Δ n) / e n) =
        fun n : ℕ ↦ ((e n - 1) / e n) * C + Δ n / e n by
      ext n; rw [add_div, mul_div_right_comm]]
    simpa using (he_pred.mul_const C).add hΔ
  convert he_ratio.mul h_inner using 1
  dsimp [C]; field_simp [h1]

/-! ### 5. Single-Wait Sampling Constraint and Lemma 1 Equivalence (Eq. (16)) -/

/-- The single-wait sampling rate constraint Eq. (16):
$K / f_{\max} \le (1 - \epsilon) \mathbb{E}[W] + \sum_{k=1}^K \mathbb{E}[Y^{[k]}]$. -/
def MeetsOneWaitConstraint (K : ℕ) (ε fmax E_W : ℝ) (E_Y : Fin K → ℝ) : Prop :=
  (K : ℝ) / fmax ≤ (1 - ε) * E_W + ∑ k : Fin K, E_Y k

/-- Unfolding lemma for `MeetsOneWaitConstraint`. -/
theorem meetsOneWaitConstraint_def (K : ℕ) (ε fmax E_W : ℝ) (E_Y : Fin K → ℝ) :
    MeetsOneWaitConstraint K ε fmax E_W E_Y =
      ((K : ℝ) / fmax ≤ (1 - ε) * E_W + ∑ k : Fin K, E_Y k) := by rfl

/-- Characterization lemma for `MeetsOneWaitConstraint`. -/
@[simp]
theorem meetsOneWaitConstraint_iff (K : ℕ) (ε fmax E_W : ℝ) (E_Y : Fin K → ℝ) :
    MeetsOneWaitConstraint K ε fmax E_W E_Y ↔
      (K : ℝ) / fmax ≤ (1 - ε) * E_W + ∑ k : Fin K, E_Y k := Iff.rfl

/-- Direct stochastic bridge connecting `MeetsStochasticMAFSamplingConstraint` (Eq. (4)) to
`MeetsOneWaitConstraint` (Eq. (16)) via SLLN (`ae_tendsto_renewalEpochRatio_of_slln`),
dominated convergence, and Wald's identity (`tendsto_expected_samplingTime_div_of_renewal`),
without any assumed limit hypothesis. -/
theorem meetsStochasticMAFSamplingConstraint_iff_meetsOneWaitConstraint
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {K : ℕ} (hK : 0 < K) {ε fmax E_W : ℝ} (hε : ε < 1) {E_Y : Fin K → ℝ}
    {M : Fin K → ℕ → Ω → ℕ} (hM_ge : ∀ k i ω, 1 ≤ M k i ω) (hM_meas : ∀ k i, Measurable (M k i))
    (hM_int : ∀ k, Integrable (fun ω ↦ (M k 0 ω : ℝ)) P)
    (hM_indep : ∀ k, Pairwise (Function.onFun (· ⟂ᵢ[P] ·) (M k)))
    (hM_ident : ∀ k i, IdentDistrib (M k i) (M k 0) P P)
    (hM_mean : ∀ k, ∫ ω, (M k 0 ω : ℝ) ∂P = 1 / (1 - ε))
    {Γ : Fin K → ℕ → Ω → ℝ} (hΓ_nonneg : ∀ k i ω, 0 ≤ Γ k i ω)
    (hΓ_int : ∀ k, Integrable (Γ k 0) P) (hΓ_ident : ∀ k i, IdentDistrib (Γ k i) (Γ k 0) P P)
    (hnonant : ∀ k r, IndepFun (fun ω ↦ ∑ i ∈ Finset.range r, M k i ω) (Γ k r) P)
    (hΓ_mean : ∀ k, ∫ ω, Γ k 0 ω ∂P = E_W + (1 / (1 - ε)) * ∑ j : Fin K, E_Y j)
    {e : Fin K → ℕ → Ω → ℕ} (he_le : ∀ k n ω, ∑ i ∈ Finset.range (e k n ω), M k i ω ≤ n)
    (he_lt : ∀ k n ω, n < ∑ i ∈ Finset.range (e k n ω + 1), M k i ω)
    {S : Fin K → ℕ → Ω → ℝ} (hS_meas : ∀ k n, AEStronglyMeasurable (S k n) P)
    (hS_ge : ∀ k n ω, ∑ i ∈ Finset.range (e k n ω), Γ k i ω ≤ S k n ω)
    (hS_le : ∀ k n ω, S k n ω ≤ ∑ i ∈ Finset.range (e k n ω + 1), Γ k i ω) :
    MeetsStochasticMAFSamplingConstraint P fmax S ↔ MeetsOneWaitConstraint K ε fmax E_W E_Y := by
  have hS_int : ∀ k n, Integrable (S k n) P := fun k ↦ integrable_of_renewal_sandwich
    (hM_ge k) (hΓ_nonneg k) (hΓ_int k) (hΓ_ident k) (he_le k) (hS_meas k) (hS_ge k) (hS_le k)
  rw [meetsStochasticMAFSamplingConstraint_iff hS_int, meetsMAFSamplingConstraint_iff,
    meetsOneWaitConstraint_iff]
  have h1 : 1 - ε ≠ 0 := sub_ne_zero.mpr hε.ne'
  have hlim : ∀ k : Fin K, Filter.Tendsto (fun n : ℕ ↦ (∫ ω, S k n ω ∂P) / (n : ℝ))
      Filter.atTop (nhds ((1 - ε) * E_W + ∑ j : Fin K, E_Y j)) := fun k ↦ by
    have h := tendsto_expected_samplingTime_div_of_renewal hε (hM_ge k) (hM_meas k) (hM_int k)
      (hM_indep k) (hM_ident k) (hM_mean k) (hΓ_nonneg k) (hΓ_int k) (hΓ_ident k)
      (hnonant k) (he_le k) (he_lt k) (hS_meas k) (hS_ge k) (hS_le k)
    rw [hΓ_mean k] at h; convert h using 2; field_simp [h1]
  rw [forall_congr' fun k ↦ by
    rw [avgInterSamplingLiminf_eq_of_tendsto_div (hlim k), EReal.coe_le_coe_iff]]
  exact ⟨fun h ↦ h ⟨0, hK⟩, fun h _ ↦ h⟩

/-- Direct stochastic bridge from `MeetsStochasticMAFSamplingConstraint` (Eq. (4)) to
`MeetsOneWaitConstraint` (Eq. (16)) specialized to stationary epoch durations
`stationaryEpochGamma (M_epoch k i · ω) (W_epoch k i · · ω) (Y_epoch k i · · ω)` (Eq. (14)),
deriving integrability and the epoch expectation `E_W + (1 / (1 - ε)) * ∑ j, E_Y j` from the
probabilistic Wald identity (`wald_geom_service_time`). -/
theorem meetsStochasticMAFSamplingConstraint_iff_meetsOneWaitConstraint_of_epoch
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {K : ℕ} (hK : 0 < K) {ε fmax E_W : ℝ} (hε : ε < 1) {E_Y : Fin K → ℝ}
    {M_epoch : Fin K → ℕ → Fin K → Ω → ℕ} {W_epoch Y_epoch : Fin K → ℕ → Fin K → ℕ → Ω → ℝ}
    (hM_ge : ∀ k i ω, 1 ≤ M_epoch k i k ω) (hM_meas : ∀ k i j, Measurable (M_epoch k i j))
    (hM_int : ∀ k j, Integrable (fun ω ↦ (M_epoch k 0 j ω : ℝ)) P)
    (hM_indep : ∀ k, Pairwise (Function.onFun (· ⟂ᵢ[P] ·) (fun i ω ↦ M_epoch k i k ω)))
    (hM_ident : ∀ k i, IdentDistrib (fun ω ↦ M_epoch k i k ω) (fun ω ↦ M_epoch k 0 k ω) P P)
    (hM_mean : ∀ k j, ∫ ω, (M_epoch k 0 j ω : ℝ) ∂P = 1 / (1 - ε))
    (hW_nonneg : ∀ k i j m ω, 0 ≤ W_epoch k i j m ω)
    (hW_int : ∀ k, Integrable (fun ω ↦
      totalEpochWaiting (fun j ↦ M_epoch k 0 j ω) (fun j m ↦ W_epoch k 0 j m ω)) P)
    (hW_mean : ∀ k, ∫ ω, totalEpochWaiting (fun j ↦ M_epoch k 0 j ω)
      (fun j m ↦ W_epoch k 0 j m ω) ∂P = E_W)
    (hY_nonneg : ∀ k i j m ω, 0 ≤ Y_epoch k i j m ω)
    (hY_int : ∀ k j m, Integrable (Y_epoch k 0 j m) P)
    (hY_mean : ∀ k j m, ∫ ω, Y_epoch k 0 j m ω ∂P = E_Y j)
    (hMY_indep : ∀ k j m, IndepFun
      (Set.indicator {ω | m < M_epoch k 0 j ω} (fun _ ↦ (1 : ℝ))) (Y_epoch k 0 j m) P)
    (hΓ_ident : ∀ k i, IdentDistrib
      (fun ω ↦ stationaryEpochGamma (fun j ↦ M_epoch k i j ω)
        (fun j m ↦ W_epoch k i j m ω) (fun j m ↦ Y_epoch k i j m ω))
      (fun ω ↦ stationaryEpochGamma (fun j ↦ M_epoch k 0 j ω)
        (fun j m ↦ W_epoch k 0 j m ω) (fun j m ↦ Y_epoch k 0 j m ω)) P P)
    (hnonant : ∀ k r, IndepFun (fun ω ↦ ∑ i ∈ Finset.range r, M_epoch k i k ω)
      (fun ω ↦ stationaryEpochGamma (fun j ↦ M_epoch k r j ω)
        (fun j m ↦ W_epoch k r j m ω) (fun j m ↦ Y_epoch k r j m ω)) P)
    {e : Fin K → ℕ → Ω → ℕ}
    (he_le : ∀ k n ω, ∑ i ∈ Finset.range (e k n ω), M_epoch k i k ω ≤ n)
    (he_lt : ∀ k n ω, n < ∑ i ∈ Finset.range (e k n ω + 1), M_epoch k i k ω)
    {S : Fin K → ℕ → Ω → ℝ} (hS_meas : ∀ k n, AEStronglyMeasurable (S k n) P)
    (hS_ge : ∀ k n ω, ∑ i ∈ Finset.range (e k n ω), stationaryEpochGamma
      (fun j ↦ M_epoch k i j ω) (fun j m ↦ W_epoch k i j m ω) (fun j m ↦ Y_epoch k i j m ω) ≤
      S k n ω)
    (hS_le : ∀ k n ω, S k n ω ≤ ∑ i ∈ Finset.range (e k n ω + 1), stationaryEpochGamma
      (fun j ↦ M_epoch k i j ω) (fun j m ↦ W_epoch k i j m ω) (fun j m ↦ Y_epoch k i j m ω)) :
    MeetsStochasticMAFSamplingConstraint P fmax S ↔ MeetsOneWaitConstraint K ε fmax E_W E_Y := by
  let Γ : Fin K → ℕ → Ω → ℝ := fun k i ω ↦ stationaryEpochGamma
    (fun j ↦ M_epoch k i j ω) (fun j m ↦ W_epoch k i j m ω) (fun j m ↦ Y_epoch k i j m ω)
  have hserv_int : ∀ k j,
      Integrable (fun ω ↦ ∑ m ∈ Finset.range (M_epoch k 0 j ω), Y_epoch k 0 j m ω) P :=
    fun k j ↦ integrable_sum_range_of_indepFun_nat (hM_meas k 0 j) (hM_int k j)
      (hY_nonneg k 0 j) (hY_int k j) (hY_mean k j) (hMY_indep k j)
  have hΓ_eq : ∀ k, Γ k 0 = fun ω ↦
      totalEpochWaiting (fun j ↦ M_epoch k 0 j ω) (fun j m ↦ W_epoch k 0 j m ω) +
        ∑ j : Fin K, ∑ m ∈ Finset.range (M_epoch k 0 j ω), Y_epoch k 0 j m ω := fun k ↦
    funext fun ω ↦ by dsimp [Γ]; rw [stationaryEpochGamma_eq_add, totalEpochService_def]
  have hsum_int : ∀ k, Integrable
      (fun ω ↦ ∑ j : Fin K, ∑ m ∈ Finset.range (M_epoch k 0 j ω), Y_epoch k 0 j m ω) P :=
    fun k ↦ integrable_finsetSum Finset.univ fun j _ ↦ hserv_int k j
  exact meetsStochasticMAFSamplingConstraint_iff_meetsOneWaitConstraint (Γ := Γ) hK hε hM_ge
    (fun k i ↦ hM_meas k i k) (fun k ↦ hM_int k k) hM_indep hM_ident (fun k ↦ hM_mean k k)
    (fun k i ω ↦ stationaryEpochGamma_nonneg _ (fun j m ↦ hW_nonneg k i j m ω)
      (fun j m ↦ hY_nonneg k i j m ω))
    (fun k ↦ by rw [hΓ_eq k]; exact (hW_int k).add (hsum_int k)) hΓ_ident hnonant
    (fun k ↦ by
      rw [hΓ_eq k, integral_add (hW_int k) (hsum_int k), hW_mean k,
        integral_finsetSum Finset.univ fun j _ ↦ hserv_int k j,
        Finset.sum_congr rfl fun j _ ↦ wald_geom_service_time (hM_meas k 0 j) (hM_int k j)
          (hM_mean k j) (hY_nonneg k 0 j) (hY_int k j) (hY_mean k j) (hMY_indep k j),
        ← Finset.mul_sum])
    he_le he_lt hS_meas hS_ge hS_le

/-- Under i.i.d. service times of mean `1 / μ` and `ε < 1`, `MeetsOneWaitConstraint` is equivalent
to `(1 / (1 - ε)) * (K / fmax - K / μ) ≤ E_W`. -/
theorem meetsOneWaitConstraint_exp_iff {K : ℕ} {ε fmax E_W μ : ℝ} (hε : ε < 1) :
    MeetsOneWaitConstraint K ε fmax E_W (fun _ ↦ 1 / μ) ↔
      (1 / (1 - ε)) * ((K : ℝ) / fmax - (K : ℝ) / μ) ≤ E_W := by
  rw [meetsOneWaitConstraint_iff, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one_div, one_div_mul_eq_div (1 - ε), div_le_iff₀' (sub_pos.mpr hε),
    sub_le_iff_le_add]

/-- Under `ProbabilityTheory.expMeasure μ` (`0 < μ`, `ε < 1`), `MeetsOneWaitConstraint` is
equivalent to `(1 / (1 - ε)) * (K / fmax - K / μ) ≤ E_W`. -/
theorem meetsOneWaitConstraint_expMeasure_iff {K : ℕ} {ε fmax E_W μ : ℝ}
    (hμ : 0 < μ) (hε : ε < 1) :
    MeetsOneWaitConstraint K ε fmax E_W (fun _ ↦ ∫ y, y ∂(ProbabilityTheory.expMeasure μ)) ↔
      (1 / (1 - ε)) * ((K : ℝ) / fmax - (K : ℝ) / μ) ≤ E_W := by
  simp only [TauCeti.Probability.integral_id_expMeasure hμ, ← one_div]
  exact meetsOneWaitConstraint_exp_iff hε

/-- Stationary per-process average MSE Eq. (15) under a general stochastic multi-wait policy
`W : Fin K → ℕ → Ω → ℝ` over a probability space `(Ω, P)`, evaluated directly from
`epochMSEIntegral` and `stationaryEpochGamma`. -/
def policyStationaryAvgMSE {Ω : Type*} [MeasurableSpace Ω] {K : ℕ} (P : Measure Ω)
    (θ σ : Fin K → ℝ) (M : Fin K → Ω → ℕ) (Y_last : Fin K → Ω → ℝ)
    (Y : Fin K → ℕ → Ω → ℝ) (W : Fin K → ℕ → Ω → ℝ) (k : Fin K) : ℝ :=
  stationaryAvgMSE
    (∫ ω, epochMSEIntegral (θ k) (σ k) (Y_last k ω)
      (stationaryEpochGamma (fun j ↦ M j ω) (fun j m ↦ W j m ω) (fun j m ↦ Y j m ω)) ∂P)
    (∫ ω, stationaryEpochGamma (fun j ↦ M j ω) (fun j m ↦ W j m ω) (fun j m ↦ Y j m ω) ∂P)

/-- Unfolding lemma for `policyStationaryAvgMSE`. -/
theorem policyStationaryAvgMSE_def {Ω : Type*} [MeasurableSpace Ω] {K : ℕ} (P : Measure Ω)
    (θ σ : Fin K → ℝ) (M : Fin K → Ω → ℕ) (Y_last : Fin K → Ω → ℝ)
    (Y : Fin K → ℕ → Ω → ℝ) (W : Fin K → ℕ → Ω → ℝ) (k : Fin K) :
    policyStationaryAvgMSE P θ σ M Y_last Y W k = stationaryAvgMSE
      (∫ ω, epochMSEIntegral (θ k) (σ k) (Y_last k ω)
        (stationaryEpochGamma (fun j ↦ M j ω) (fun j m ↦ W j m ω) (fun j m ↦ Y j m ω)) ∂P)
      (∫ ω, stationaryEpochGamma (fun j ↦ M j ω) (fun j m ↦ W j m ω)
        (fun j m ↦ Y j m ω) ∂P) := by rfl

/-- Stationary per-process average MSE Eq. (15) under a single epoch-initial waiting random
variable `W₀ : Ω → ℝ` over `(Ω, P)`. -/
def oneWaitStationaryAvgMSE {Ω : Type*} [MeasurableSpace Ω] {K : ℕ} (P : Measure Ω)
    (θ σ : Fin K → ℝ) (M : Fin K → Ω → ℕ) (Y_last : Fin K → Ω → ℝ)
    (Y : Fin K → ℕ → Ω → ℝ) (W₀ : Ω → ℝ) (k : Fin K) : ℝ :=
  stationaryAvgMSE
    (∫ ω, epochMSEIntegral (θ k) (σ k) (Y_last k ω)
      (W₀ ω + totalEpochService (fun j ↦ M j ω) (fun j m ↦ Y j m ω)) ∂P)
    (∫ ω, (W₀ ω + totalEpochService (fun j ↦ M j ω) (fun j m ↦ Y j m ω)) ∂P)

/-- Unfolding lemma for `oneWaitStationaryAvgMSE`. -/
theorem oneWaitStationaryAvgMSE_def {Ω : Type*} [MeasurableSpace Ω] {K : ℕ} (P : Measure Ω)
    (θ σ : Fin K → ℝ) (M : Fin K → Ω → ℕ) (Y_last : Fin K → Ω → ℝ)
    (Y : Fin K → ℕ → Ω → ℝ) (W₀ : Ω → ℝ) (k : Fin K) :
    oneWaitStationaryAvgMSE P θ σ M Y_last Y W₀ k = stationaryAvgMSE
      (∫ ω, epochMSEIntegral (θ k) (σ k) (Y_last k ω)
        (W₀ ω + totalEpochService (fun j ↦ M j ω) (fun j m ↦ Y j m ω)) ∂P)
      (∫ ω, (W₀ ω + totalEpochService (fun j ↦ M j ω) (fun j m ↦ Y j m ω)) ∂P) := by rfl

/-- Grouping a stochastic multi-wait policy `W` into
`W_tot ω = totalEpochWaiting (M · ω) (W · · ω)` at the start of the epoch yields the identical
stationary average MSE vector for all `K` processes. -/
theorem policyStationaryAvgMSE_eq_oneWait {Ω : Type*} [MeasurableSpace Ω] {K : ℕ} (P : Measure Ω)
    (θ σ : Fin K → ℝ) (M : Fin K → Ω → ℕ) (Y_last : Fin K → Ω → ℝ)
    (Y : Fin K → ℕ → Ω → ℝ) (W : Fin K → ℕ → Ω → ℝ) :
    policyStationaryAvgMSE P θ σ M Y_last Y W =
      oneWaitStationaryAvgMSE P θ σ M Y_last Y
        (fun ω ↦ totalEpochWaiting (fun j ↦ M j ω) (fun j m ↦ W j m ω)) := by
  ext k; rw [policyStationaryAvgMSE_def, oneWaitStationaryAvgMSE_def]
  simp_rw [stationaryEpochGamma_eq_add]

/-- Lemma 1: on any probability space $(\Omega, P)$ with random
attempt counts `M` (`1 ≤ M k₀ ω`), delivery ages `Y_last`, and service times `Y`, the set of
penalty values $g(\overline{\mathrm{mse}^{[1]}}, \dots, \overline{\mathrm{mse}^{[K]}})$ achievable
by nonnegative stationary multi-wait policies `W : Fin K → ℕ → Ω → ℝ` satisfying
`MeetsOneWaitConstraint` (equivalent to `MeetsStochasticMAFSamplingConstraint` via
`meetsStochasticMAFSamplingConstraint_iff_meetsOneWaitConstraint_of_epoch`) equals the set
achievable by a single nonnegative epoch-initial wait `W₀ : Ω → ℝ` satisfying the same constraint,
and their infima (`sInf`) coincide. -/
theorem lemma1_oneWait_problem_equiv {Ω : Type*} [MeasurableSpace Ω] {K : ℕ} (P : Measure Ω)
    (θ σ : Fin K → ℝ) (M : Fin K → Ω → ℕ) (k₀ : Fin K) (hM : ∀ ω, 1 ≤ M k₀ ω)
    (Y_last : Fin K → Ω → ℝ) (Y : Fin K → ℕ → Ω → ℝ)
    (g : (Fin K → ℝ) → ℝ) (ε fmax : ℝ) (E_Y : Fin K → ℝ) :
    {v : ℝ | ∃ W : Fin K → ℕ → Ω → ℝ, (∀ k m ω, 0 ≤ W k m ω) ∧ MeetsOneWaitConstraint K ε fmax
        (∫ ω, totalEpochWaiting (fun j ↦ M j ω) (fun j m ↦ W j m ω) ∂P) E_Y ∧
        v = g (policyStationaryAvgMSE P θ σ M Y_last Y W)} =
      {v : ℝ | ∃ W₀ : Ω → ℝ, (∀ ω, 0 ≤ W₀ ω) ∧
        MeetsOneWaitConstraint K ε fmax (∫ ω, W₀ ω ∂P) E_Y ∧
        v = g (oneWaitStationaryAvgMSE P θ σ M Y_last Y W₀)} ∧
    sInf {v : ℝ | ∃ W : Fin K → ℕ → Ω → ℝ, (∀ k m ω, 0 ≤ W k m ω) ∧
        MeetsOneWaitConstraint K ε fmax
          (∫ ω, totalEpochWaiting (fun j ↦ M j ω) (fun j m ↦ W j m ω) ∂P) E_Y ∧
        v = g (policyStationaryAvgMSE P θ σ M Y_last Y W)} =
      sInf {v : ℝ | ∃ W₀ : Ω → ℝ, (∀ ω, 0 ≤ W₀ ω) ∧
        MeetsOneWaitConstraint K ε fmax (∫ ω, W₀ ω ∂P) E_Y ∧
        v = g (oneWaitStationaryAvgMSE P θ σ M Y_last Y W₀)} := by
  refine (fun h ↦ ⟨h, congrArg sInf h⟩) ?_
  ext v; constructor
  · rintro ⟨W, hW_nonneg, hW_constr, rfl⟩
    exact ⟨_, fun ω ↦ totalEpochWaiting_nonneg _ (fun k m ↦ hW_nonneg k m ω), hW_constr,
      congrArg g (policyStationaryAvgMSE_eq_oneWait P θ σ M Y_last Y W)⟩
  · rintro ⟨W₀, hW₀_nonneg, hW₀_constr, rfl⟩
    have htot : (fun ω ↦ totalEpochWaiting (fun j ↦ M j ω)
        (fun j m ↦ singleWaitPolicy k₀ (W₀ ω) j m)) = W₀ :=
      funext fun ω ↦ totalEpochWaiting_singleWaitPolicy k₀ (hM ω) (W₀ ω)
    exact ⟨fun k m ω ↦ singleWaitPolicy k₀ (W₀ ω) k m,
      fun k m ω ↦ singleWaitPolicy_nonneg k₀ (hW₀_nonneg ω) k m, by rwa [htot],
      by rw [policyStationaryAvgMSE_eq_oneWait, htot]⟩

/-- Companion Lemma 1 corollary connecting `MeetsStochasticMAFSamplingConstraint` (Eq. (4))
directly to `MeetsOneWaitConstraint` (Eq. (16)) and `oneWaitStationaryAvgMSE` for both a general
stationary multi-wait policy `W` and its grouped `singleWaitPolicy` realization. -/
theorem lemma1_stochasticMAF_singleWait_equiv {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : ℕ} (hK : 0 < K)
    {ε fmax : ℝ} (hε : ε < 1) {E_Y : Fin K → ℝ}
    (θ σ : Fin K → ℝ) (M : Fin K → Ω → ℕ) (k₀ : Fin K) (hM_k₀ : ∀ ω, 1 ≤ M k₀ ω)
    (Y_last : Fin K → Ω → ℝ) (Y W : Fin K → ℕ → Ω → ℝ)
    {M_epoch : Fin K → ℕ → Fin K → Ω → ℕ} {W_epoch Y_epoch : Fin K → ℕ → Fin K → ℕ → Ω → ℝ}
    (hM_ge : ∀ k i ω, 1 ≤ M_epoch k i k ω) (hM_meas : ∀ k i j, Measurable (M_epoch k i j))
    (hM_int : ∀ k j, Integrable (fun ω ↦ (M_epoch k 0 j ω : ℝ)) P)
    (hM_indep : ∀ k, Pairwise (Function.onFun (· ⟂ᵢ[P] ·) (fun i ω ↦ M_epoch k i k ω)))
    (hM_ident : ∀ k i, IdentDistrib (fun ω ↦ M_epoch k i k ω) (fun ω ↦ M_epoch k 0 k ω) P P)
    (hM_mean : ∀ k j, ∫ ω, (M_epoch k 0 j ω : ℝ) ∂P = 1 / (1 - ε))
    (hW_nonneg : ∀ k i j m ω, 0 ≤ W_epoch k i j m ω)
    (hW_int : ∀ k, Integrable (fun ω ↦
      totalEpochWaiting (fun j ↦ M_epoch k 0 j ω) (fun j m ↦ W_epoch k 0 j m ω)) P)
    (hW_mean : ∀ k, ∫ ω, totalEpochWaiting (fun j ↦ M_epoch k 0 j ω)
        (fun j m ↦ W_epoch k 0 j m ω) ∂P =
      ∫ ω, totalEpochWaiting (fun j ↦ M j ω) (fun j m ↦ W j m ω) ∂P)
    (hY_nonneg : ∀ k i j m ω, 0 ≤ Y_epoch k i j m ω)
    (hY_int : ∀ k j m, Integrable (Y_epoch k 0 j m) P)
    (hY_mean : ∀ k j m, ∫ ω, Y_epoch k 0 j m ω ∂P = E_Y j)
    (hMY_indep : ∀ k j m, IndepFun
      (Set.indicator {ω | m < M_epoch k 0 j ω} (fun _ ↦ (1 : ℝ))) (Y_epoch k 0 j m) P)
    (hΓ_ident : ∀ k i, IdentDistrib
      (fun ω ↦ stationaryEpochGamma (fun j ↦ M_epoch k i j ω)
        (fun j m ↦ W_epoch k i j m ω) (fun j m ↦ Y_epoch k i j m ω))
      (fun ω ↦ stationaryEpochGamma (fun j ↦ M_epoch k 0 j ω)
        (fun j m ↦ W_epoch k 0 j m ω) (fun j m ↦ Y_epoch k 0 j m ω)) P P)
    (hnonant : ∀ k r, IndepFun (fun ω ↦ ∑ i ∈ Finset.range r, M_epoch k i k ω)
      (fun ω ↦ stationaryEpochGamma (fun j ↦ M_epoch k r j ω)
        (fun j m ↦ W_epoch k r j m ω) (fun j m ↦ Y_epoch k r j m ω)) P)
    {e : Fin K → ℕ → Ω → ℕ}
    (he_le : ∀ k n ω, ∑ i ∈ Finset.range (e k n ω), M_epoch k i k ω ≤ n)
    (he_lt : ∀ k n ω, n < ∑ i ∈ Finset.range (e k n ω + 1), M_epoch k i k ω)
    {S : Fin K → ℕ → Ω → ℝ} (hS_meas : ∀ k n, AEStronglyMeasurable (S k n) P)
    (hS_ge : ∀ k n ω, ∑ i ∈ Finset.range (e k n ω), stationaryEpochGamma
      (fun j ↦ M_epoch k i j ω) (fun j m ↦ W_epoch k i j m ω) (fun j m ↦ Y_epoch k i j m ω) ≤
      S k n ω)
    (hS_le : ∀ k n ω, S k n ω ≤ ∑ i ∈ Finset.range (e k n ω + 1), stationaryEpochGamma
      (fun j ↦ M_epoch k i j ω) (fun j m ↦ W_epoch k i j m ω) (fun j m ↦ Y_epoch k i j m ω)) :
    (MeetsStochasticMAFSamplingConstraint P fmax S ↔ MeetsOneWaitConstraint K ε fmax
        (∫ ω, totalEpochWaiting (fun j ↦ M j ω) (fun j m ↦ W j m ω) ∂P) E_Y) ∧
    policyStationaryAvgMSE P θ σ M Y_last Y W = oneWaitStationaryAvgMSE P θ σ M Y_last Y
        (fun ω ↦ totalEpochWaiting (fun j ↦ M j ω) (fun j m ↦ W j m ω)) ∧
    policyStationaryAvgMSE P θ σ M Y_last Y
        (fun k m ω ↦ singleWaitPolicy k₀
          (totalEpochWaiting (fun j ↦ M j ω) (fun j m ↦ W j m ω)) k m) =
      oneWaitStationaryAvgMSE P θ σ M Y_last Y
        (fun ω ↦ totalEpochWaiting (fun j ↦ M j ω) (fun j m ↦ W j m ω)) := by
  refine ⟨meetsStochasticMAFSamplingConstraint_iff_meetsOneWaitConstraint_of_epoch hK hε
      hM_ge hM_meas hM_int hM_indep hM_ident hM_mean hW_nonneg hW_int hW_mean
      hY_nonneg hY_int hY_mean hMY_indep hΓ_ident hnonant he_le he_lt hS_meas hS_ge hS_le,
    policyStationaryAvgMSE_eq_oneWait P θ σ M Y_last Y W, ?_⟩
  rw [policyStationaryAvgMSE_eq_oneWait]; congr 1; ext ω
  exact totalEpochWaiting_singleWaitPolicy k₀ (hM_k₀ ω) _

/-! ### 6. Remark 1: Activity and Monotonicity of the Sampling Constraint -/

/-- Remark 1 (part 1): when `fmax > μ` (`0 < K`, `0 < μ`, `ε ≤ 1`), the sampling constraint is
strictly inactive for every nonnegative expected waiting time `0 ≤ E_W`. -/
theorem remark1_constraint_inactive_of_mu_lt_fmax {K : ℕ} (hK : 0 < K)
    {μ fmax ε E_W : ℝ} (hμ : 0 < μ) (hμf : μ < fmax) (hε₁ : ε ≤ 1) (hW : 0 ≤ E_W) :
    (K : ℝ) / fmax < (1 - ε) * E_W + ∑ _k : Fin K, (1 / μ) := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
  linarith [div_lt_div_of_pos_left (Nat.cast_pos.mpr hK) hμ hμf,
    mul_nonneg (sub_nonneg.mpr hε₁) hW]

/-- When `μ ≤ fmax`, `MeetsOneWaitConstraint` is automatically satisfied by every `0 ≤ E_W`. -/
theorem remark1_constraint_inactive_of_mu_le_fmax {K : ℕ}
    {μ fmax ε E_W : ℝ} (hμ : 0 < μ) (hμf : μ ≤ fmax) (hε₁ : ε ≤ 1) (hW : 0 ≤ E_W) :
    MeetsOneWaitConstraint K ε fmax E_W (fun _ ↦ 1 / μ) := by
  rw [meetsOneWaitConstraint_iff, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one_div]
  linarith [div_le_div_of_nonneg_left (Nat.cast_nonneg K) hμ hμf,
    mul_nonneg (sub_nonneg.mpr hε₁) hW]

/-- Minimum required average waiting time `(1 / (1 - ε)) * (K / fmax - K / μ)` when the sampling
rate constraint is binding (`fmax < μ`). -/
def bindingAvgWait (K : ℕ) (μ ε fmax : ℝ) : ℝ :=
  (1 / (1 - ε)) * ((K : ℝ) / fmax - (K : ℝ) / μ)

/-- Unfolding lemma for `bindingAvgWait`. -/
theorem bindingAvgWait_def (K : ℕ) (μ ε fmax : ℝ) :
    bindingAvgWait K μ ε fmax = (1 / (1 - ε)) * ((K : ℝ) / fmax - (K : ℝ) / μ) := by rfl

/-- When `0 < fmax < μ`, `0 < K`, and `ε < 1`, `bindingAvgWait` is strictly positive. -/
theorem remark1_bindingAvgWait_pos {K : ℕ} (hK : 0 < K)
    {μ ε fmax : ℝ} (hf : 0 < fmax) (hfμ : fmax < μ) (hε : ε < 1) :
    0 < bindingAvgWait K μ ε fmax := by
  rw [bindingAvgWait_def]
  exact mul_pos (one_div_pos.mpr (sub_pos.mpr hε))
    (sub_pos.mpr (div_lt_div_of_pos_left (Nat.cast_pos.mpr hK) hf hfμ))

/-- Remark 1 (part 2): when the sampling constraint is binding (`0 < fmax < μ`), the required
average waiting time `bindingAvgWait K μ ε fmax` strictly increases with $\epsilon \in [0, 1)$. -/
theorem remark1_strictMonoOn_bindingAvgWait_eps {K : ℕ} (hK : 0 < K)
    {μ fmax : ℝ} (hf : 0 < fmax) (hfμ : fmax < μ) :
    StrictMonoOn (fun ε ↦ bindingAvgWait K μ ε fmax) (Set.Ico 0 1) := by
  intro ε₁ _ ε₂ hε₂ hlt; dsimp only; rw [bindingAvgWait_def, bindingAvgWait_def]
  exact mul_lt_mul_of_pos_right
    (one_div_lt_one_div_of_lt (sub_pos.mpr hε₂.2) (sub_lt_sub_left hlt 1))
    (sub_pos.mpr (div_lt_div_of_pos_left (Nat.cast_pos.mpr hK) hf hfμ))

end Papers.arxiv_2209_11213

end
