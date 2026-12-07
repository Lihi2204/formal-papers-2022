module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengyuan Lee, Guanding Yu, Huaiyu Dai,
   "Privacy-Preserving Decentralized Inference with Graph Neural Networks in Wireless Networks",
   arXiv:2208.06963 (v2), https://arxiv.org/abs/2208.06963. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06963.OptimalSignaling
public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Probability.Distributions.GaussianSum
import Papers.arxiv_2208_06963.SignalingLDP
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# SNR-Privacy Trade-off, Privacy-Guaranteed Training, and D2D Sum-Rate Model

This module formalizes Sections 4.3, 5, and 7.1 of Lee, Yu, and Dai, *Privacy-Preserving
Decentralized Inference with Graph Neural Networks in Wireless Networks* (`arXiv:2208.06963v2`),
proved under standard Lean axioms:

1. **SNR-Privacy Trade-off Function (`Section 4.3`, `Definition 3`, `(20)-(21)`)**:
   - `aircompTradeoffFn`, `AircompAchievablePair`, `PrivacyLimitedRegion`, and
     `SNRLimitedRegion`.
   - Continuity on `(0, ∞)` (and across `ℝ`, including at `epsThresholdZero`), monotonicity on
     `[0, ∞)`, strict monotonicity on `[0, epsThresholdZero]`, and constancy on
     `[epsThresholdZero, ∞)`.
   - Exact feasibility characterization `aircompAchievablePair_iff_exists_feasible` equating
     achievable pairs `(ρ, ε)` (`0 < ρ`, `0 < ε`) with existence of aligned AirComp signaling
     parameters `(C, α, β)` achieving SNR `ρ` and privacy budget `≤ ε`, plus the region partition
     and hyperparameter monotonicity theorems.
2. **Privacy-Guaranteed Training Algorithm Forward Pass (`Section 5`, `(22)`)**:
   - `aircompTrainingAgg` for first-layer (`k = 0`) and subsequent-layer (`k > 0`) modified
     aggregation.
   - Exact signal-recovery identities (`aircompTrainingAgg_first_eq_receivedDiv`,
     `aircompTrainingAgg_succ_eq_receivedDiv`), Gaussian laws (`hasLaw_aircompTrainingAgg_first`,
     `hasLaw_aircompTrainingAgg_succ`), unbiased Bochner expectations, and rescaled noise
     covariance matrices `(aircompSNR net C β v)⁻¹ • 1` and `(net.σSq v / minNeighborPower) • 1`.
3. **D2D Sum-Rate Maximization Graphical Model (`Section 7.1`, `(30)`, `Fig. 5`)**:
   - Complete interference graph `d2dInterferenceGraph`, `d2dSINR`, `d2dSumRate`, and the
     explicit non-degenerate `N = 3` intended-domain witness `exists_intended_d2d_aircomp_network`
     jointly inhabiting `AircompFeasible`, `PrivacyLimitedRegion`, `d2dSumRate > 0`, and
     `theorem1_aircomp_targetBudget`.

## Main declarations

- `Papers.arxiv_2208_06963.netWithBudget`: network copy with target privacy budget `ε > 0`.
- `Papers.arxiv_2208_06963.aircompTradeoffFn`,
  `Papers.arxiv_2208_06963.AircompAchievablePair`,
  `Papers.arxiv_2208_06963.PrivacyLimitedRegion`,
  `Papers.arxiv_2208_06963.SNRLimitedRegion`: trade-off curve and region partition.
- `Papers.arxiv_2208_06963.aircompTradeoffFn_continuousOn`,
  `Papers.arxiv_2208_06963.aircompTradeoffFn_monotoneOn`,
  `Papers.arxiv_2208_06963.aircompAchievablePair_iff_exists_feasible`,
  `Papers.arxiv_2208_06963.aircompAchievable_partition`: analytical, operational, and
  monotonicity properties of the trade-off region.
- `Papers.arxiv_2208_06963.aircompTrainingAgg`,
  `Papers.arxiv_2208_06963.aircompTrainingAgg_first_eq_receivedDiv`,
  `Papers.arxiv_2208_06963.hasLaw_aircompTrainingAgg_first`,
  `Papers.arxiv_2208_06963.hasLaw_aircompTrainingAgg_succ`: modified forward pass `(22)` and
  its exact mean/covariance laws.
- `Papers.arxiv_2208_06963.d2dInterferenceGraph`, `Papers.arxiv_2208_06963.d2dSINR`,
  `Papers.arxiv_2208_06963.d2dSumRate`,
  `Papers.arxiv_2208_06963.exists_intended_d2d_aircomp_network`: sum-rate maximization model
  and joint non-vacuity witness.

## Source correspondence

From `main.tex` (`arXiv:2208.06963v2`):

- `Section 4.3` (`(20)`), `Definition 3`, `Section 4.3` (`(21)`), `Fig. 2`:
  `aircompTradeoffFn`, `AircompAchievablePair`, `PrivacyLimitedRegion`,
  `SNRLimitedRegion`, `aircompTradeoffFn_continuousOn`,
  `aircompTradeoffFn_monotoneOn`, `aircompAchievablePair_iff_exists_feasible`,
  `aircompAchievable_partition`.
- `Section 5`, `(22)`: `aircompTrainingAgg`,
  `aircompTrainingAgg_first_eq_receivedDiv`, `aircompTrainingAgg_succ_eq_receivedDiv`,
  `hasLaw_aircompTrainingAgg_first`, `hasLaw_aircompTrainingAgg_succ`.
- `Section 7.1`, `Fig. 5`, `(30)`:
  `d2dInterferenceGraph`, `d2dSINR`, `d2dSumRate`, `exists_intended_d2d_aircomp_network`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2208_06963

/-! ### 0. Budget-Parameterized Network Helper and Upstream Bridges -/

section BudgetHelper

variable {V : Type*} {G : Digraph V}

/-- Replace the uniform target privacy budget `εStar` of a `WirelessNetwork` with a positive
scalar budget `ε > 0`, preserving channel gains, power limits, noise variances, and `δ`. -/
def netWithBudget (net : WirelessNetwork G) (ε : ℝ) (hε : 0 < ε) : WirelessNetwork G where
  g := net.g
  P := net.P
  σSq := net.σSq
  εStar := fun _ ↦ ε
  δ := net.δ
  hP := net.hP
  hg := net.hg
  hσ := net.hσ
  hε := fun _ ↦ hε
  hδ_pos := net.hδ_pos
  hδ_le := net.hδ_le

@[simp] lemma netWithBudget_g (net : WirelessNetwork G) (ε : ℝ) (hε : 0 < ε) :
    (netWithBudget net ε hε).g = net.g := by rfl

@[simp] lemma netWithBudget_P (net : WirelessNetwork G) (ε : ℝ) (hε : 0 < ε) :
    (netWithBudget net ε hε).P = net.P := by rfl

@[simp] lemma netWithBudget_σSq (net : WirelessNetwork G) (ε : ℝ) (hε : 0 < ε) :
    (netWithBudget net ε hε).σSq = net.σSq := by rfl

@[simp] lemma netWithBudget_εStar (net : WirelessNetwork G) (ε : ℝ) (hε : 0 < ε) :
    (netWithBudget net ε hε).εStar = fun _ ↦ ε := by rfl

@[simp] lemma netWithBudget_δ (net : WirelessNetwork G) (ε : ℝ) (hε : 0 < ε) :
    (netWithBudget net ε hε).δ = net.δ := by rfl

@[simp] lemma receivedPower_netWithBudget (net : WirelessNetwork G) (ε : ℝ) (hε : 0 < ε)
    (u v : V) :
    receivedPower (netWithBudget net ε hε) u v = receivedPower net u v := by rfl

end BudgetHelper

section NetworkBridges

variable {V : Type*} [Fintype V] {G : Digraph V} [DecidableRel G.Adj]

@[simp] lemma minNeighborPower_netWithBudget (net : WirelessNetwork G) (ε : ℝ) (hε : 0 < ε)
    (v : V) (hv : (inNeighborFinset G v).Nonempty) :
    minNeighborPower (netWithBudget net ε hε) v hv = minNeighborPower net v hv := by rfl

@[simp] lemma aircompReceivedFirstMean_netWithBudget {K dNode dEdge dHidden : ℕ}
    (gnn : WirelessGNN G K dNode dEdge dHidden) (net : WirelessNetwork G)
    (ε : ℝ) (hε : 0 < ε) (α : V → ℝ) (v : V) (x : V → EuclideanSpace ℝ (Fin dNode)) :
    aircompReceivedFirstMean gnn (netWithBudget net ε hε) α v x =
      aircompReceivedFirstMean gnn net α v x := by rfl

@[simp] lemma aircompNoiseVariance_netWithBudget (net : WirelessNetwork G) (ε : ℝ) (hε : 0 < ε)
    (β : V → ℝ) (v : V) :
    aircompNoiseVariance (netWithBudget net ε hε) β v = aircompNoiseVariance net β v := by rfl

@[simp] lemma aircompSNR_netWithBudget (net : WirelessNetwork G) (ε : ℝ) (hε : 0 < ε)
    (C : ℝ) (β : V → ℝ) (v : V) :
    aircompSNR (netWithBudget net ε hε) C β v = aircompSNR net C β v := by rfl

@[simp] lemma aircompPrivacyBudget_netWithBudget (net : WirelessNetwork G) (ε : ℝ) (hε : 0 < ε)
    (C : ℝ) (β : V → ℝ) (v : V) :
    aircompPrivacyBudget (netWithBudget net ε hε) C β v =
      aircompPrivacyBudget net C β v := by rfl

private lemma epsThresholdZero_eq (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) :
    epsThresholdZero net v hv =
      Real.sqrt (8 * Real.log (1.25 / net.δ) * minNeighborPower net v hv / net.σSq v) :=
  epsThresholdZero_def net v hv

private lemma optimalAircompSNR_eq (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) :
    optimalAircompSNR net v hv =
      min (minNeighborPower net v hv / net.σSq v)
        (net.εStar v ^ 2 / (8 * Real.log (1.25 / net.δ))) :=
  optimalAircompSNR_def net v hv

omit [Fintype V] [DecidableRel G.Adj] in
private lemma eight_log_pos_local (net : WirelessNetwork G) :
    0 < 8 * Real.log (1.25 / net.δ) := by
  have h1 : 1 < 1.25 / net.δ := (one_lt_div net.hδ_pos).mpr (by linarith [net.hδ_le])
  exact mul_pos (by norm_num) (Real.log_pos h1)

private lemma epsThresholdZero_sq_local (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) :
    epsThresholdZero net v hv ^ 2 =
      8 * Real.log (1.25 / net.δ) * minNeighborPower net v hv / net.σSq v := by
  rw [epsThresholdZero_eq, Real.sq_sqrt]
  exact div_nonneg
    (mul_nonneg (eight_log_pos_local net).le (minNeighborPower_pos net v hv).le)
    (net.hσ v).le

private lemma epsThresholdZero_sq_div_eight_log (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) :
    epsThresholdZero net v hv ^ 2 / (8 * Real.log (1.25 / net.δ)) =
      minNeighborPower net v hv / net.σSq v := by
  have hL := eight_log_pos_local net
  rw [epsThresholdZero_sq_local, div_div, mul_comm (net.σSq v), ← div_div,
    mul_div_cancel_left₀ _ hL.ne']

end NetworkBridges

/-! ### 1. SNR-Privacy Trade-off Function (`Definition 3`, `Section 4.3`, `(20)-(21)`) -/

section Tradeoff

variable {V : Type*} [Fintype V] {G : Digraph V} [DecidableRel G.Adj]

/-- SNR-privacy trade-off function $\rho_v^{\max}(\epsilon_v)$ (`Definition 3`, `(21)`):
equals $\epsilon_v^2 / (8 \ln(1.25 / \delta))$ for $\epsilon_v \le \epsilon_v^{(0)}$, and
saturates at the wireless channel ceiling $\min_{u \in N(v)} |g_{uv}|^2 P_u / \sigma_v^2$ for
$\epsilon_v > \epsilon_v^{(0)}$. -/
def aircompTradeoffFn (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) (ε : ℝ) : ℝ :=
  if ε ≤ epsThresholdZero net v hv then
    ε ^ 2 / (8 * Real.log (1.25 / net.δ))
  else
    minNeighborPower net v hv / net.σSq v

/-- Unapplied definitional equation for `aircompTradeoffFn`. -/
lemma aircompTradeoffFn_def (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) :
    aircompTradeoffFn net v hv = fun ε ↦
      if ε ≤ epsThresholdZero net v hv then
        ε ^ 2 / (8 * Real.log (1.25 / net.δ))
      else
        minNeighborPower net v hv / net.σSq v := by rfl

/-- Pointwise evaluation formula `(21)` for `aircompTradeoffFn`. -/
@[simp] lemma aircompTradeoffFn_apply (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) (ε : ℝ) :
    aircompTradeoffFn net v hv ε =
      if ε ≤ epsThresholdZero net v hv then
        ε ^ 2 / (8 * Real.log (1.25 / net.δ))
      else
        minNeighborPower net v hv / net.σSq v := by rfl

/-- Closed-form equivalence `aircompTradeoffFn net v hv ε = min (P_min / σ_v^2) (ε^2 / (8 ln))`
for all `ε ≥ 0`. -/
theorem aircompTradeoffFn_eq_min (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) {ε : ℝ} (hε : 0 ≤ ε) :
    aircompTradeoffFn net v hv ε =
      min (minNeighborPower net v hv / net.σSq v) (ε ^ 2 / (8 * Real.log (1.25 / net.δ))) := by
  have hL := eight_log_pos_local net
  have hE0 := epsThresholdZero_pos net v hv
  have hE0_div := epsThresholdZero_sq_div_eight_log net v hv
  rw [aircompTradeoffFn_apply]
  split_ifs with hle
  · have hsq : ε ^ 2 ≤ epsThresholdZero net v hv ^ 2 := pow_le_pow_left₀ hε hle 2
    have hdiv : ε ^ 2 / (8 * Real.log (1.25 / net.δ)) ≤ minNeighborPower net v hv / net.σSq v := by
      rw [← hE0_div]
      exact div_le_div_of_nonneg_right hsq hL.le
    exact (min_eq_right hdiv).symm
  · have hgt : epsThresholdZero net v hv < ε := lt_of_not_ge hle
    have hsq : epsThresholdZero net v hv ^ 2 < ε ^ 2 := pow_lt_pow_left₀ hgt hE0.le (by norm_num)
    have hdiv : minNeighborPower net v hv / net.σSq v < ε ^ 2 / (8 * Real.log (1.25 / net.δ)) := by
      rw [← hE0_div]
      exact div_lt_div_of_pos_right hsq hL
    exact (min_eq_left hdiv.le).symm

/-- Agreement between the trade-off curve `(21)` evaluated at `net.εStar v` and the optimal
achievable SNR `optimalAircompSNR` (`(20)`). -/
theorem aircompTradeoffFn_at_εStar (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) :
    aircompTradeoffFn net v hv (net.εStar v) = optimalAircompSNR net v hv := by
  rw [aircompTradeoffFn_eq_min net v hv (net.hε v).le, optimalAircompSNR_eq]

/-- Agreement between `aircompTradeoffFn net v hv ε` and `optimalAircompSNR` on the budget-replaced
network `netWithBudget net ε hε` for any `ε > 0`. -/
theorem aircompTradeoffFn_eq_optimalAircompSNR (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) {ε : ℝ} (hε : 0 < ε) :
    aircompTradeoffFn net v hv ε = optimalAircompSNR (netWithBudget net ε hε) v hv := by
  rw [aircompTradeoffFn_eq_min net v hv hε.le, optimalAircompSNR_eq]
  simp only [minNeighborPower_netWithBudget, netWithBudget_σSq, netWithBudget_εStar,
    netWithBudget_δ]

/-- Nonnegativity of `aircompTradeoffFn` on `ℝ`. -/
theorem aircompTradeoffFn_nonneg (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) (ε : ℝ) :
    0 ≤ aircompTradeoffFn net v hv ε := by
  rw [aircompTradeoffFn_apply]
  split_ifs
  · exact div_nonneg (sq_nonneg _) (eight_log_pos_local net).le
  · exact div_nonneg (minNeighborPower_pos net v hv).le (net.hσ v).le

/-- Strict positivity of `aircompTradeoffFn` for positive privacy budgets `ε > 0`. -/
theorem aircompTradeoffFn_pos (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) {ε : ℝ} (hε : 0 < ε) :
    0 < aircompTradeoffFn net v hv ε := by
  rw [aircompTradeoffFn_apply]
  split_ifs
  · exact div_pos (sq_pos_of_pos hε) (eight_log_pos_local net)
  · exact div_pos (minNeighborPower_pos net v hv) (net.hσ v)

/-- Continuity of `aircompTradeoffFn` everywhere on `ℝ`, matching the privacy-limited and
SNR-limited branches at `epsThresholdZero net v hv`. -/
theorem continuous_aircompTradeoffFn (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) :
    Continuous (aircompTradeoffFn net v hv) := by
  rw [aircompTradeoffFn_def]
  refine Continuous.if ?_ ?_ continuous_const
  · intro ε hε
    change ε ∈ frontier (Set.Iic _) at hε
    rw [frontier_Iic, Set.mem_singleton_iff] at hε
    subst hε
    exact epsThresholdZero_sq_div_eight_log net v hv
  · exact (continuous_pow 2).div_const _

/-- Continuity of `aircompTradeoffFn` on `(0, ∞)`. -/
theorem aircompTradeoffFn_continuousOn (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) :
    ContinuousOn (aircompTradeoffFn net v hv) (Set.Ioi 0) :=
  (continuous_aircompTradeoffFn net v hv).continuousOn

/-- Continuity of `aircompTradeoffFn` at the critical threshold `epsThresholdZero net v hv`. -/
theorem continuousAt_aircompTradeoffFn_thresholdZero (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) :
    ContinuousAt (aircompTradeoffFn net v hv) (epsThresholdZero net v hv) :=
  (continuous_aircompTradeoffFn net v hv).continuousAt

/-- Monotonicity of `aircompTradeoffFn` on `[0, ∞)`. -/
theorem aircompTradeoffFn_monotoneOn (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) :
    MonotoneOn (aircompTradeoffFn net v hv) (Set.Ici 0) := by
  intro ε₁ hε₁ ε₂ hε₂ hle
  rw [aircompTradeoffFn_eq_min net v hv hε₁, aircompTradeoffFn_eq_min net v hv hε₂]
  have hsq : ε₁ ^ 2 ≤ ε₂ ^ 2 := pow_le_pow_left₀ hε₁ hle 2
  have hdiv : ε₁ ^ 2 / (8 * Real.log (1.25 / net.δ)) ≤
      ε₂ ^ 2 / (8 * Real.log (1.25 / net.δ)) :=
    div_le_div_of_nonneg_right hsq (eight_log_pos_local net).le
  exact min_le_min le_rfl hdiv

/-- Strict monotonicity of `aircompTradeoffFn` on the privacy-limited interval
`[0, epsThresholdZero net v hv]`. -/
theorem aircompTradeoffFn_strictMonoOn_Icc (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) :
    StrictMonoOn (aircompTradeoffFn net v hv) (Set.Icc 0 (epsThresholdZero net v hv)) := by
  intro ε₁ hε₁ ε₂ hε₂ hlt
  rw [aircompTradeoffFn_apply, aircompTradeoffFn_apply,
    ite_eq_left_iff.mpr (fun h ↦ absurd hε₁.2 h),
    ite_eq_left_iff.mpr (fun h ↦ absurd hε₂.2 h)]
  exact div_lt_div_of_pos_right (pow_lt_pow_left₀ hlt hε₁.1 (by norm_num))
    (eight_log_pos_local net)

/-- Constancy of `aircompTradeoffFn` on the SNR-limited half-line
`[epsThresholdZero net v hv, ∞)`. -/
theorem aircompTradeoffFn_eq_of_ge_epsThresholdZero (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) {ε : ℝ} (hε : epsThresholdZero net v hv ≤ ε) :
    aircompTradeoffFn net v hv ε = minNeighborPower net v hv / net.σSq v := by
  rw [aircompTradeoffFn_apply]
  split_ifs with hle
  · have heq : ε = epsThresholdZero net v hv := le_antisymm hle hε
    rw [heq, epsThresholdZero_sq_div_eight_log]
  · rfl

/-- Achievable `(ρ, ε)` SNR-privacy pair at node `v` (`Definition 3`, `main.tex:487`):
`0 < ε`, `0 ≤ ρ`, and `ρ ≤ aircompTradeoffFn net v hv ε`. -/
def AircompAchievablePair (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) (ρ ε : ℝ) : Prop :=
  0 < ε ∧ 0 ≤ ρ ∧ ρ ≤ aircompTradeoffFn net v hv ε

@[simp] lemma aircompAchievablePair_iff (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) (ρ ε : ℝ) :
    AircompAchievablePair net v hv ρ ε ↔
      0 < ε ∧ 0 ≤ ρ ∧ ρ ≤ aircompTradeoffFn net v hv ε := by rfl

/-- Privacy-limited sub-region of achievable `(ρ, ε)` pairs (`ε ≤ epsThresholdZero net v hv`). -/
def PrivacyLimitedRegion (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) (ρ ε : ℝ) : Prop :=
  AircompAchievablePair net v hv ρ ε ∧ ε ≤ epsThresholdZero net v hv

@[simp] lemma privacyLimitedRegion_iff (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) (ρ ε : ℝ) :
    PrivacyLimitedRegion net v hv ρ ε ↔
      AircompAchievablePair net v hv ρ ε ∧ ε ≤ epsThresholdZero net v hv := by rfl

/-- SNR-limited sub-region of achievable `(ρ, ε)` pairs (`epsThresholdZero net v hv < ε`). -/
def SNRLimitedRegion (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) (ρ ε : ℝ) : Prop :=
  AircompAchievablePair net v hv ρ ε ∧ epsThresholdZero net v hv < ε

@[simp] lemma snrLimitedRegion_iff (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) (ρ ε : ℝ) :
    SNRLimitedRegion net v hv ρ ε ↔
      AircompAchievablePair net v hv ρ ε ∧ epsThresholdZero net v hv < ε := by rfl

/-- Operational characterization of achievable `(ρ, ε)` pairs (`main.tex:487`): for `0 < ρ` and
`0 < ε`, `AircompAchievablePair net v hv ρ ε` holds if and only if there exists a feasible AirComp
signal-design scheme `(C, α, β)` satisfying the privacy budget `ε` and attaining exact SNR `ρ`. -/
theorem aircompAchievablePair_iff_exists_feasible (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) :
    AircompAchievablePair net v hv ρ ε ↔
      ∃ C α β, AircompFeasible (netWithBudget net ε hε) v C α β ∧
        aircompSNR net C β v = ρ := by
  let net' := netWithBudget net ε hε
  constructor
  · intro hpair
    obtain ⟨_, _, hle⟩ := (aircompAchievablePair_iff net v hv ρ ε).mp hpair
    have hopt_feas : AircompFeasible net' v (optimalAlignedAmp net' v hv)
        (optimalAlpha net' v hv) (optimalBeta net' v hv) :=
      aircompFeasible_optimal net' v hv
    have hopt_snr : aircompSNR net' (optimalAlignedAmp net' v hv)
        (optimalBeta net' v hv) v = optimalAircompSNR net' v hv :=
      aircompSNR_optimal_eq net' v hv
    have hopt_eq : optimalAircompSNR net' v hv = aircompTradeoffFn net v hv ε :=
      (aircompTradeoffFn_eq_optimalAircompSNR net v hv hε).symm
    have hρ_le_opt : ρ ≤ optimalAircompSNR net' v hv := by rwa [hopt_eq]
    rcases hopt_feas with ⟨hC_opt, halign_opt, hbounds_opt, hpriv_opt⟩
    have hopt_pos : 0 < optimalAircompSNR net' v hv := lt_of_lt_of_le hρ hρ_le_opt
    let r : ℝ := Real.sqrt (ρ / optimalAircompSNR net' v hv)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos hρ hopt_pos)
    have hr_sq : r ^ 2 = ρ / optimalAircompSNR net' v hv :=
      Real.sq_sqrt (div_pos hρ hopt_pos).le
    have hr_sq_le : r ^ 2 ≤ 1 := by
      rw [hr_sq]
      exact (div_le_one hopt_pos).mpr hρ_le_opt
    have hr_le : r ≤ 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt ((div_le_one hopt_pos).mpr hρ_le_opt)
    let C := r * optimalAlignedAmp net' v hv
    let α : V → ℝ := fun u ↦ r ^ 2 * optimalAlpha net' v hv u
    let β : V → ℝ := optimalBeta net' v hv
    refine ⟨C, α, β, ⟨mul_pos hr_pos hC_opt, ?_, ?_, ?_⟩, ?_⟩
    · intro u hu
      have hmul : α u * net'.P u = r ^ 2 * (optimalAlpha net' v hv u * net'.P u) := by
        dsimp [α]; ring
      dsimp [C]
      rw [hmul, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr_pos.le]
      calc
        ‖net'.g u v‖ * (r * Real.sqrt (optimalAlpha net' v hv u * net'.P u))
            = r * (‖net'.g u v‖ * Real.sqrt (optimalAlpha net' v hv u * net'.P u)) := by ring
        _ = r * optimalAlignedAmp net' v hv := by rw [halign_opt u hu]
    · intro u hu
      obtain ⟨hα0, hα1, hβ0, hβ1⟩ := hbounds_opt u hu
      have hα_pos : 0 < α u := mul_pos (sq_pos_of_pos hr_pos) hα0
      have hα_le_opt : α u ≤ optimalAlpha net' v hv u :=
        mul_le_of_le_one_left hα0.le hr_sq_le
      exact ⟨hα_pos, hα_le_opt.trans hα1, hβ0, by linarith⟩
    · have hpb0 : 0 ≤ aircompPrivacyBudget net' (optimalAlignedAmp net' v hv) β v := by
        rw [aircompPrivacyBudget_def]
        exact mul_nonneg (div_nonneg (mul_nonneg zero_le_two hC_opt.le) (Real.sqrt_nonneg _))
          (privacyLogFactor_pos net'.hδ_pos net'.hδ_le).le
      have hpb_eq : aircompPrivacyBudget net' C β v =
          r * aircompPrivacyBudget net' (optimalAlignedAmp net' v hv) β v := by
        dsimp [C]
        rw [aircompPrivacyBudget_def, aircompPrivacyBudget_def]
        ring
      rw [hpb_eq]
      exact (mul_le_of_le_one_left hpb0 hr_le).trans hpriv_opt
    · have hvar_pos : 0 < aircompNoiseVariance net' β v :=
        aircompNoiseVariance_pos net' fun u hu ↦ (hbounds_opt u hu).2.2.1
      have hvar_eq : aircompNoiseVariance net' β v =
          optimalAlignedAmp net' v hv ^ 2 / optimalAircompSNR net' v hv := by
        have h1 : optimalAlignedAmp net' v hv ^ 2 / aircompNoiseVariance net' β v =
            optimalAircompSNR net' v hv := by
          simpa [aircompSNR_def] using hopt_snr
        have h2 := ((div_eq_iff hvar_pos.ne').mp h1).symm
        rw [mul_comm] at h2
        exact (eq_div_iff hopt_pos.ne').mpr h2
      rw [aircompSNR_def, ← aircompNoiseVariance_netWithBudget net ε hε β v]
      change C ^ 2 / aircompNoiseVariance net' β v = ρ
      rw [hvar_eq]
      dsimp [C]
      rw [mul_pow, hr_sq]
      field_simp [hC_opt.ne', hopt_pos.ne']
  · rintro ⟨C, α, β, hfeas, hsnr⟩
    refine ⟨hε, hρ.le, ?_⟩
    have href := (aircompFeasible_iff_reformulated net' v hv C β).mp ⟨α, hfeas⟩
    have hle_pwr := aircompSNR_le_powerBound net' v hv C β href
    have hle_priv := aircompSNR_le_privacyBound net' v hv C β href
    rw [aircompSNR_netWithBudget, hsnr, minNeighborPower_netWithBudget,
      netWithBudget_σSq] at hle_pwr
    rw [aircompSNR_netWithBudget, hsnr, netWithBudget_εStar, netWithBudget_δ] at hle_priv
    rw [aircompTradeoffFn_eq_min net v hv hε.le]
    exact le_min hle_pwr hle_priv

/-- Any strictly positive achievable pair `(ρ, ε)` with `ε ≤ 1` admits a concrete feasible
signal-design scheme `(C, α, β)` achieving exact SNR `ρ` and `(ε, δ)`-client-level LDP across
all `ClientAdjacent` feature assignments. -/
theorem aircompAchievablePair_exists_clientLDP {K dNode dEdge dHidden : ℕ}
    (gnn : WirelessGNN G K dNode dEdge dHidden) (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) {ρ ε : ℝ} (hρ : 0 < ρ)
    (hpair : AircompAchievablePair net v hv ρ ε) (hε1 : ε ≤ 1) :
    ∃ C α β,
      AircompFeasible (netWithBudget net ε ((aircompAchievablePair_iff net v hv ρ ε).mp hpair).1)
        v C α β ∧
      aircompSNR net C β v = ρ ∧
      ∀ {x x' : V → EuclideanSpace ℝ (Fin dNode)}, ClientAdjacent x x' →
        IsApproxIndistinguishable ε net.δ
          (multivariateGaussian (aircompReceivedFirstMean gnn net α v x)
            (aircompNoiseVariance net β v • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ)))
          (multivariateGaussian (aircompReceivedFirstMean gnn net α v x')
            (aircompNoiseVariance net β v • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ))) := by
  have hε : 0 < ε := ((aircompAchievablePair_iff net v hv ρ ε).mp hpair).1
  obtain ⟨C, α, β, hfeas, hsnr⟩ :=
    (aircompAchievablePair_iff_exists_feasible net v hv hρ hε).mp hpair
  rcases hfeas with ⟨hC, halign, hbounds, hpriv⟩
  refine ⟨C, α, β, ⟨hC, halign, hbounds, hpriv⟩, hsnr, fun hadj ↦ ?_⟩
  have hβ : ∀ u ∈ inNeighborFinset G v, 0 ≤ β u := fun u hu ↦ (hbounds u hu).2.2.1
  have hres := theorem1_aircomp_targetBudget gnn (netWithBudget net ε hε) hC halign hβ hpriv hε1
    hadj
  simpa only [aircompReceivedFirstMean_netWithBudget, aircompNoiseVariance_netWithBudget,
    netWithBudget_εStar, netWithBudget_δ] using hres

/-- Partition of the achievable region into the disjoint `PrivacyLimitedRegion`
(`ε ≤ epsThresholdZero`) and `SNRLimitedRegion` (`epsThresholdZero < ε`) (`Fig. 2`). -/
theorem aircompAchievable_partition (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) (ρ ε : ℝ) :
    (AircompAchievablePair net v hv ρ ε ↔
      PrivacyLimitedRegion net v hv ρ ε ∨ SNRLimitedRegion net v hv ρ ε) ∧
    ¬ (PrivacyLimitedRegion net v hv ρ ε ∧ SNRLimitedRegion net v hv ρ ε) := by
  refine ⟨⟨fun h ↦ ?_, ?_⟩, fun ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ ↦ not_lt_of_ge h1 h2⟩
  · by_cases hle : ε ≤ epsThresholdZero net v hv
    · exact Or.inl ⟨h, hle⟩
    · exact Or.inr ⟨h, lt_of_not_ge hle⟩
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h

/-- In the privacy-limited region (`0 ≤ ε < ε' ≤ epsThresholdZero`), increasing `ε` strictly
increases the SNR ceiling `aircompTradeoffFn`. -/
theorem aircompTradeoffFn_strictMono_privacyLimited (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) {ε ε' : ℝ} (hε : 0 ≤ ε) (hlt : ε < ε')
    (hlim : ε' ≤ epsThresholdZero net v hv) :
    aircompTradeoffFn net v hv ε < aircompTradeoffFn net v hv ε' :=
  aircompTradeoffFn_strictMonoOn_Icc net v hv ⟨hε, hlt.le.trans hlim⟩
    ⟨hε.trans hlt.le, hlim⟩ hlt

/-- In the SNR-limited region (`epsThresholdZero ≤ ε ≤ ε'`), increasing `ε` preserves the SNR
ceiling `aircompTradeoffFn`. -/
theorem aircompTradeoffFn_const_snrLimited (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) {ε ε' : ℝ}
    (hlim : epsThresholdZero net v hv ≤ ε) (hle : ε ≤ ε') :
    aircompTradeoffFn net v hv ε' = aircompTradeoffFn net v hv ε := by
  rw [aircompTradeoffFn_eq_of_ge_epsThresholdZero net v hv (hlim.trans hle),
    aircompTradeoffFn_eq_of_ge_epsThresholdZero net v hv hlim]

/-- In the SNR-limited region of `net₁`, strictly increasing `minNeighborPower` (at fixed `δ`
and `σSq v`) strictly increases `aircompTradeoffFn net _ v hv ε`. -/
theorem aircompTradeoffFn_strictLt_of_power_snrLimited (net₁ net₂ : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) {ε : ℝ}
    (hδ : net₁.δ = net₂.δ) (hlim : epsThresholdZero net₁ v hv < ε)
    (hσ : net₂.σSq v = net₁.σSq v)
    (hpwr : minNeighborPower net₁ v hv < minNeighborPower net₂ v hv) :
    aircompTradeoffFn net₁ v hv ε < aircompTradeoffFn net₂ v hv ε := by
  have h1 : aircompTradeoffFn net₁ v hv ε = minNeighborPower net₁ v hv / net₁.σSq v :=
    aircompTradeoffFn_eq_of_ge_epsThresholdZero net₁ v hv hlim.le
  have hdiv : minNeighborPower net₁ v hv / net₁.σSq v <
      minNeighborPower net₂ v hv / net₂.σSq v := by
    rw [hσ]
    exact div_lt_div_of_pos_right hpwr (net₁.hσ v)
  have hE1 : minNeighborPower net₁ v hv / net₁.σSq v <
      ε ^ 2 / (8 * Real.log (1.25 / net₂.δ)) := by
    rw [← hδ, ← epsThresholdZero_sq_div_eight_log net₁ v hv]
    exact div_lt_div_of_pos_right
      (pow_lt_pow_left₀ hlim (epsThresholdZero_pos net₁ v hv).le (by norm_num))
      (eight_log_pos_local net₁)
  have hε0 : 0 ≤ ε := (epsThresholdZero_pos net₁ v hv).le.trans hlim.le
  rw [h1, aircompTradeoffFn_eq_min net₂ v hv hε0]
  exact lt_min hdiv hE1

/-- In the SNR-limited region of `net₁`, strictly decreasing `σSq v` (at fixed `δ` and
`minNeighborPower`) strictly increases `aircompTradeoffFn net _ v hv ε`. -/
theorem aircompTradeoffFn_strictLt_of_sigma_snrLimited (net₁ net₂ : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) {ε : ℝ}
    (hδ : net₁.δ = net₂.δ) (hlim : epsThresholdZero net₁ v hv < ε)
    (hpwr : minNeighborPower net₂ v hv = minNeighborPower net₁ v hv)
    (hσ : net₂.σSq v < net₁.σSq v) :
    aircompTradeoffFn net₁ v hv ε < aircompTradeoffFn net₂ v hv ε := by
  have h1 : aircompTradeoffFn net₁ v hv ε = minNeighborPower net₁ v hv / net₁.σSq v :=
    aircompTradeoffFn_eq_of_ge_epsThresholdZero net₁ v hv hlim.le
  have hdiv : minNeighborPower net₁ v hv / net₁.σSq v <
      minNeighborPower net₂ v hv / net₂.σSq v := by
    rw [hpwr]
    exact div_lt_div_of_pos_left (minNeighborPower_pos net₁ v hv) (net₂.hσ v) hσ
  have hE1 : minNeighborPower net₁ v hv / net₁.σSq v <
      ε ^ 2 / (8 * Real.log (1.25 / net₂.δ)) := by
    rw [← hδ, ← epsThresholdZero_sq_div_eight_log net₁ v hv]
    exact div_lt_div_of_pos_right
      (pow_lt_pow_left₀ hlim (epsThresholdZero_pos net₁ v hv).le (by norm_num))
      (eight_log_pos_local net₁)
  have hε0 : 0 ≤ ε := (epsThresholdZero_pos net₁ v hv).le.trans hlim.le
  rw [h1, aircompTradeoffFn_eq_min net₂ v hv hε0]
  exact lt_min hdiv hE1

end Tradeoff

/-! ### 2. Privacy-Guaranteed Training Algorithm Forward Pass (`Section 5`, `(22)`) -/

section TrainingForward

variable {V : Type*} [Fintype V] {G : Digraph V} [DecidableRel G.Adj]
  {K dNode dEdge dHidden : ℕ}

/-- Modified neighborhood aggregation `(22)` in the privacy-guaranteed
training algorithm:
- at layer `k = 0` (first GNN layer `k = 1` in `(22)`), adds rescaled artificial and channel
  noise `(|g_{uv}| / C) √(β_u P_u) m_u` and `C⁻¹ n` to the normalized first-layer messages;
- at layers `k > 0`, adds `(√(minNeighborPower net v hv))⁻¹ n` to `aggMessage`. -/
def aircompTrainingAgg (gnn : WirelessGNN G K dNode dEdge dHidden) (net : WirelessNetwork G)
    (embed : EuclideanSpace ℝ (Fin dNode) → EuclideanSpace ℝ (Fin dHidden))
    (v : V) (hv : (inNeighborFinset G v).Nonempty) (C : ℝ) (β : V → ℝ)
    (x : V → EuclideanSpace ℝ (Fin dNode))
    (mNoise : V → EuclideanSpace ℝ (Fin dHidden))
    (nNoise : EuclideanSpace ℝ (Fin dHidden)) (k : Fin K) :
    EuclideanSpace ℝ (Fin dHidden) :=
  if k.1 = 0 then
    ∑ u ∈ inNeighborFinset G v,
      (gnn.fM1Norm (x u) (gnn.edgeFeat v u) +
        (‖net.g u v‖ / C * Real.sqrt (β u * net.P u)) • mNoise u) +
      C⁻¹ • nNoise
  else
    aggMessage gnn embed x k v + (Real.sqrt (minNeighborPower net v hv))⁻¹ • nNoise

/-- Unapplied definitional equation for `aircompTrainingAgg`. -/
lemma aircompTrainingAgg_def (gnn : WirelessGNN G K dNode dEdge dHidden) (net : WirelessNetwork G)
    (embed : EuclideanSpace ℝ (Fin dNode) → EuclideanSpace ℝ (Fin dHidden))
    (v : V) (hv : (inNeighborFinset G v).Nonempty) (C : ℝ) (β : V → ℝ)
    (x : V → EuclideanSpace ℝ (Fin dNode))
    (mNoise : V → EuclideanSpace ℝ (Fin dHidden))
    (nNoise : EuclideanSpace ℝ (Fin dHidden)) :
    aircompTrainingAgg gnn net embed v hv C β x mNoise nNoise = fun k ↦
      if k.1 = 0 then
        ∑ u ∈ inNeighborFinset G v,
          (gnn.fM1Norm (x u) (gnn.edgeFeat v u) +
            (‖net.g u v‖ / C * Real.sqrt (β u * net.P u)) • mNoise u) +
          C⁻¹ • nNoise
      else
        aggMessage gnn embed x k v + (Real.sqrt (minNeighborPower net v hv))⁻¹ • nNoise := by rfl

/-- Evaluation of `aircompTrainingAgg` at layer `0` (first layer `k = 1` in `(22)`). -/
@[simp] lemma aircompTrainingAgg_zero (gnn : WirelessGNN G K dNode dEdge dHidden)
    (net : WirelessNetwork G)
    (embed : EuclideanSpace ℝ (Fin dNode) → EuclideanSpace ℝ (Fin dHidden))
    (v : V) (hv : (inNeighborFinset G v).Nonempty) (C : ℝ) (β : V → ℝ)
    (x : V → EuclideanSpace ℝ (Fin dNode))
    (mNoise : V → EuclideanSpace ℝ (Fin dHidden))
    (nNoise : EuclideanSpace ℝ (Fin dHidden)) (hK : 0 < K) :
    aircompTrainingAgg gnn net embed v hv C β x mNoise nNoise ⟨0, hK⟩ =
      ∑ u ∈ inNeighborFinset G v,
        (gnn.fM1Norm (x u) (gnn.edgeFeat v u) +
          (‖net.g u v‖ / C * Real.sqrt (β u * net.P u)) • mNoise u) +
        C⁻¹ • nNoise := by rfl

/-- Evaluation of `aircompTrainingAgg` at subsequent layers `0 < k.1`. -/
@[simp] lemma aircompTrainingAgg_succ (gnn : WirelessGNN G K dNode dEdge dHidden)
    (net : WirelessNetwork G)
    (embed : EuclideanSpace ℝ (Fin dNode) → EuclideanSpace ℝ (Fin dHidden))
    (v : V) (hv : (inNeighborFinset G v).Nonempty) (C : ℝ) (β : V → ℝ)
    (x : V → EuclideanSpace ℝ (Fin dNode))
    (mNoise : V → EuclideanSpace ℝ (Fin dHidden))
    (nNoise : EuclideanSpace ℝ (Fin dHidden)) {k : Fin K} (hk : 0 < k.1) :
    aircompTrainingAgg gnn net embed v hv C β x mNoise nNoise k =
      aggMessage gnn embed x k v + (Real.sqrt (minNeighborPower net v hv))⁻¹ • nNoise := by
  rw [aircompTrainingAgg_def gnn]
  simp only [hk.ne', ↓reduceIte]

/-- Exact signal-recovery identity at layer 1 (`k = 0`): whenever neighbor amplitudes satisfy
`|g_{uv}| √(α_u P_u) = C > 0`, the modified training forward pass `(22)` equals `C⁻¹ •` the
actual noisy first-iteration AirComp received vector `(8)`. -/
theorem aircompTrainingAgg_first_eq_receivedDiv
    (gnn : WirelessGNN G K dNode dEdge dHidden) (net : WirelessNetwork G)
    (embed : EuclideanSpace ℝ (Fin dNode) → EuclideanSpace ℝ (Fin dHidden))
    (v : V) (hv : (inNeighborFinset G v).Nonempty) {C : ℝ} (hC : 0 < C) {α : V → ℝ} (β : V → ℝ)
    (halign : ∀ u ∈ inNeighborFinset G v, ‖net.g u v‖ * Real.sqrt (α u * net.P u) = C)
    (x : V → EuclideanSpace ℝ (Fin dNode))
    (mNoise : V → EuclideanSpace ℝ (Fin dHidden))
    (nNoise : EuclideanSpace ℝ (Fin dHidden)) (hK : 0 < K) :
    aircompTrainingAgg gnn net embed v hv C β x mNoise nNoise ⟨0, hK⟩ =
      C⁻¹ • (aircompReceivedFirstMean gnn net α v x +
        (∑ u ∈ inNeighborFinset G v, (‖net.g u v‖ * Real.sqrt (β u * net.P u)) • mNoise u) +
        nNoise) := by
  rw [aircompTrainingAgg_zero, aircompReceivedFirstMean_def]
  have hmean :
      C⁻¹ • (∑ u ∈ inNeighborFinset G v,
        (‖net.g u v‖ * Real.sqrt (α u * net.P u)) • gnn.fM1Norm (x u) (gnn.edgeFeat v u)) =
      ∑ u ∈ inNeighborFinset G v, gnn.fM1Norm (x u) (gnn.edgeFeat v u) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [halign u hu, smul_smul, inv_mul_cancel₀ hC.ne', one_smul]
  have hnoise :
      C⁻¹ • (∑ u ∈ inNeighborFinset G v, (‖net.g u v‖ * Real.sqrt (β u * net.P u)) • mNoise u) =
      ∑ u ∈ inNeighborFinset G v,
        (‖net.g u v‖ / C * Real.sqrt (β u * net.P u)) • mNoise u := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [smul_smul, div_eq_mul_inv]
    congr 1
    ring
  rw [smul_add, smul_add, hmean, hnoise, Finset.sum_add_distrib, add_assoc]

/-- Exact signal-recovery identity at subsequent layers (`0 < k.1`): dividing the phase-aligned
subsequent AirComp received vector `(5)` by `√(minNeighborPower net v hv)` yields the modified
forward pass `(22)`. -/
theorem aircompTrainingAgg_succ_eq_receivedDiv
    (gnn : WirelessGNN G K dNode dEdge dHidden) (net : WirelessNetwork G)
    (embed : EuclideanSpace ℝ (Fin dNode) → EuclideanSpace ℝ (Fin dHidden))
    (v : V) (hv : (inNeighborFinset G v).Nonempty) (C : ℝ) (β : V → ℝ)
    (x : V → EuclideanSpace ℝ (Fin dNode))
    (mNoise : V → EuclideanSpace ℝ (Fin dHidden))
    (nNoise : EuclideanSpace ℝ (Fin dHidden)) {k : Fin K} (hk : 0 < k.1) :
    aircompTrainingAgg gnn net embed v hv C β x mNoise nNoise k =
      (Real.sqrt (minNeighborPower net v hv))⁻¹ •
        ((∑ u ∈ inNeighborFinset G v,
          (‖net.g u v‖ * Real.sqrt (aircompOptimalGamma net v hv u * net.P u)) •
            (gnn.layers k).fM (hiddenState gnn embed x k.1 u) (gnn.edgeFeat v u)) +
          nNoise) := by
  rw [aircompTrainingAgg_succ gnn _ _ _ _ _ _ _ _ _ hk, smul_add,
    aircompSubsequent_unbiased net v hv, aggMessage_def gnn]

private lemma hasLaw_smul_multivariateGaussian_gen {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin dHidden)} {μ : EuclideanSpace ℝ (Fin dHidden)}
    {S : Matrix (Fin dHidden) (Fin dHidden) ℝ}
    (hX : HasLaw X (multivariateGaussian μ S) P) (hS : S.PosSemidef) (c : ℝ) :
    HasLaw (fun ω ↦ c • X ω) (multivariateGaussian (c • μ) (c ^ 2 • S)) P := by
  have hmap := TauCeti.Probability.map_add_smul_multivariateGaussian μ hS 0 c
  simp only [zero_add] at hmap
  have hf : HasLaw (fun z : EuclideanSpace ℝ (Fin dHidden) ↦ (0 : EuclideanSpace ℝ (Fin dHidden)) +
      c • z) (multivariateGaussian (c • μ) (c ^ 2 • S)) (multivariateGaussian μ S) :=
    ⟨(by fun_prop : Measurable _).aemeasurable, by simpa only [zero_add] using hmap⟩
  simpa only [zero_add] using hf.fun_comp hX

/-- Multivariate Gaussian law of the first-layer modified forward pass `(22)` (`k = 0`): mean
`∑_{u ∈ N(v)} fM1Norm (x u) (e_{vu})` and covariance `(aircompNoiseVariance net β v / C^2) • 1`. -/
theorem hasLaw_aircompTrainingAgg_first {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (gnn : WirelessGNN G K dNode dEdge dHidden) (net : WirelessNetwork G)
    (embed : EuclideanSpace ℝ (Fin dNode) → EuclideanSpace ℝ (Fin dHidden))
    (v : V) (hv : (inNeighborFinset G v).Nonempty) {C : ℝ} (hC : 0 < C) {β : V → ℝ}
    (x : V → EuclideanSpace ℝ (Fin dNode))
    {m : V → Ω → EuclideanSpace ℝ (Fin dHidden)} {n : Ω → EuclideanSpace ℝ (Fin dHidden)}
    (hm_indep : iIndepFun m P)
    (hm_law : ∀ u ∈ inNeighborFinset G v, HasLaw (m u) (multivariateGaussian 0 1) P)
    (hn_law : HasLaw n
      (multivariateGaussian 0 (net.σSq v • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ))) P)
    (hmn_indep : IndepFun
      (fun ω ↦ ∑ u ∈ inNeighborFinset G v,
        (‖net.g u v‖ * Real.sqrt (β u * net.P u)) • m u ω) n P)
    (hβ : ∀ u ∈ inNeighborFinset G v, 0 ≤ β u) (hK : 0 < K) :
    HasLaw
      (fun ω ↦ aircompTrainingAgg gnn net embed v hv C β x (fun u ↦ m u ω) (n ω) ⟨0, hK⟩)
      (multivariateGaussian
        (∑ u ∈ inNeighborFinset G v, gnn.fM1Norm (x u) (gnn.edgeFeat v u))
        ((aircompNoiseVariance net β v / C ^ 2) •
          (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ))) P := by
  let α : V → ℝ := fun u ↦ C ^ 2 / receivedPower net u v
  have halign : ∀ u ∈ inNeighborFinset G v, ‖net.g u v‖ * Real.sqrt (α u * net.P u) = C := by
    intro u hu
    rw [mem_inNeighborFinset] at hu
    have hg_ne : ‖net.g u v‖ ≠ 0 := norm_ne_zero_iff.mpr (net.hg u v hu)
    have hPu_ne : net.P u ≠ 0 := (net.hP u).ne'
    have hterm : α u * net.P u = (C / ‖net.g u v‖) ^ 2 := by
      dsimp [α]
      rw [receivedPower_def]
      field_simp [hg_ne, hPu_ne]
    rw [hterm, Real.sqrt_sq (div_nonneg hC.le (norm_nonneg _)), mul_div_cancel₀ _ hg_ne]
  have hlaw_rec := hasLaw_aircompReceivedFirst gnn net α β v x hm_indep hm_law hn_law hmn_indep hβ
  have hpsd :
      (aircompNoiseVariance net β v • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (aircompNoiseVariance_pos net hβ).le
  have hscaled := hasLaw_smul_multivariateGaussian_gen hlaw_rec hpsd C⁻¹
  have hmean :
      C⁻¹ • aircompReceivedFirstMean gnn net α v x =
        ∑ u ∈ inNeighborFinset G v, gnn.fM1Norm (x u) (gnn.edgeFeat v u) := by
    rw [aircompReceivedFirstMean_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [halign u hu, smul_smul, inv_mul_cancel₀ hC.ne', one_smul]
  have hcov :
      (C⁻¹) ^ 2 • (aircompNoiseVariance net β v • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ)) =
        (aircompNoiseVariance net β v / C ^ 2) •
          (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ) := by
    rw [smul_smul, inv_pow, div_eq_mul_inv, mul_comm]
  have hfn :
      (fun ω ↦ C⁻¹ • (aircompReceivedFirstMean gnn net α v x +
        (∑ u ∈ inNeighborFinset G v, (‖net.g u v‖ * Real.sqrt (β u * net.P u)) • m u ω) + n ω)) =
      fun ω ↦ aircompTrainingAgg gnn net embed v hv C β x (fun u ↦ m u ω) (n ω) ⟨0, hK⟩ := by
    funext ω
    exact (aircompTrainingAgg_first_eq_receivedDiv gnn net embed v hv hC β halign x
      (fun u ↦ m u ω) (n ω) hK).symm
  rwa [hmean, hcov, hfn] at hscaled

/-- Unbiased Bochner expectation of the first-layer modified forward pass `(22)`:
equals `∑_{u ∈ N(v)} fM1Norm (x u) (e_{vu})`. -/
theorem integral_aircompTrainingAgg_first {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (gnn : WirelessGNN G K dNode dEdge dHidden) (net : WirelessNetwork G)
    (embed : EuclideanSpace ℝ (Fin dNode) → EuclideanSpace ℝ (Fin dHidden))
    (v : V) (hv : (inNeighborFinset G v).Nonempty) {C : ℝ} (hC : 0 < C) {β : V → ℝ}
    (x : V → EuclideanSpace ℝ (Fin dNode))
    {m : V → Ω → EuclideanSpace ℝ (Fin dHidden)} {n : Ω → EuclideanSpace ℝ (Fin dHidden)}
    (hm_indep : iIndepFun m P)
    (hm_law : ∀ u ∈ inNeighborFinset G v, HasLaw (m u) (multivariateGaussian 0 1) P)
    (hn_law : HasLaw n
      (multivariateGaussian 0 (net.σSq v • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ))) P)
    (hmn_indep : IndepFun
      (fun ω ↦ ∑ u ∈ inNeighborFinset G v,
        (‖net.g u v‖ * Real.sqrt (β u * net.P u)) • m u ω) n P)
    (hβ : ∀ u ∈ inNeighborFinset G v, 0 ≤ β u) (hK : 0 < K) :
    ∫ ω, aircompTrainingAgg gnn net embed v hv C β x (fun u ↦ m u ω) (n ω) ⟨0, hK⟩ ∂P =
      ∑ u ∈ inNeighborFinset G v, gnn.fM1Norm (x u) (gnn.edgeFeat v u) :=
  TauCeti.Probability.integral_of_hasLaw_multivariateGaussian
    (hasLaw_aircompTrainingAgg_first gnn net embed v hv hC x hm_indep hm_law hn_law hmn_indep hβ
      hK)

/-- Effective covariance matrix of the first-layer modified forward pass `(22)`:
equals `(aircompNoiseVariance net β v / C^2) • 1 = (aircompSNR net C β v)⁻¹ • 1`. -/
theorem covMatrix_aircompTrainingAgg_first {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (gnn : WirelessGNN G K dNode dEdge dHidden) (net : WirelessNetwork G)
    (embed : EuclideanSpace ℝ (Fin dNode) → EuclideanSpace ℝ (Fin dHidden))
    (v : V) (hv : (inNeighborFinset G v).Nonempty) {C : ℝ} (hC : 0 < C) {β : V → ℝ}
    (x : V → EuclideanSpace ℝ (Fin dNode))
    {m : V → Ω → EuclideanSpace ℝ (Fin dHidden)} {n : Ω → EuclideanSpace ℝ (Fin dHidden)}
    (hm_indep : iIndepFun m P)
    (hm_law : ∀ u ∈ inNeighborFinset G v, HasLaw (m u) (multivariateGaussian 0 1) P)
    (hn_law : HasLaw n
      (multivariateGaussian 0 (net.σSq v • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ))) P)
    (hmn_indep : IndepFun
      (fun ω ↦ ∑ u ∈ inNeighborFinset G v,
        (‖net.g u v‖ * Real.sqrt (β u * net.P u)) • m u ω) n P)
    (hβ : ∀ u ∈ inNeighborFinset G v, 0 ≤ β u) (hK : 0 < K) :
    TauCeti.covMatrix
      (P.map (fun ω ↦
        aircompTrainingAgg gnn net embed v hv C β x (fun u ↦ m u ω) (n ω) ⟨0, hK⟩)) =
      (aircompSNR net C β v)⁻¹ • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ) := by
  have hlaw := hasLaw_aircompTrainingAgg_first gnn net embed v hv hC x
    hm_indep hm_law hn_law hmn_indep hβ hK
  have hpsd :
      ((aircompNoiseVariance net β v / C ^ 2) •
        (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul
      (div_nonneg (aircompNoiseVariance_pos net hβ).le (sq_nonneg C))
  rw [hlaw.map_eq, TauCeti.Probability.covMatrix_multivariateGaussian _ hpsd,
    aircompSNR_def, inv_div]

/-- Covariance matrix of the first-layer modified forward pass `(22)` written directly as
`(aircompNoiseVariance net β v / C^2) • 1`. -/
theorem covMatrix_aircompTrainingAgg_first_eq_noiseVarDiv {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (gnn : WirelessGNN G K dNode dEdge dHidden) (net : WirelessNetwork G)
    (embed : EuclideanSpace ℝ (Fin dNode) → EuclideanSpace ℝ (Fin dHidden))
    (v : V) (hv : (inNeighborFinset G v).Nonempty) {C : ℝ} (hC : 0 < C) {β : V → ℝ}
    (x : V → EuclideanSpace ℝ (Fin dNode))
    {m : V → Ω → EuclideanSpace ℝ (Fin dHidden)} {n : Ω → EuclideanSpace ℝ (Fin dHidden)}
    (hm_indep : iIndepFun m P)
    (hm_law : ∀ u ∈ inNeighborFinset G v, HasLaw (m u) (multivariateGaussian 0 1) P)
    (hn_law : HasLaw n
      (multivariateGaussian 0 (net.σSq v • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ))) P)
    (hmn_indep : IndepFun
      (fun ω ↦ ∑ u ∈ inNeighborFinset G v,
        (‖net.g u v‖ * Real.sqrt (β u * net.P u)) • m u ω) n P)
    (hβ : ∀ u ∈ inNeighborFinset G v, 0 ≤ β u) (hK : 0 < K) :
    TauCeti.covMatrix
      (P.map (fun ω ↦
        aircompTrainingAgg gnn net embed v hv C β x (fun u ↦ m u ω) (n ω) ⟨0, hK⟩)) =
      (aircompNoiseVariance net β v / C ^ 2) •
        (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ) := by
  rw [covMatrix_aircompTrainingAgg_first gnn net embed v hv hC x hm_indep hm_law hn_law
    hmn_indep hβ hK, aircompSNR_def, inv_div]

/-- Multivariate Gaussian law of subsequent layers (`0 < k.1`) of `(22)`: mean
`aggMessage gnn embed x k v` and covariance `(net.σSq v / minNeighborPower net v hv) • 1`. -/
theorem hasLaw_aircompTrainingAgg_succ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (gnn : WirelessGNN G K dNode dEdge dHidden) (net : WirelessNetwork G)
    (embed : EuclideanSpace ℝ (Fin dNode) → EuclideanSpace ℝ (Fin dHidden))
    (v : V) (hv : (inNeighborFinset G v).Nonempty) (C : ℝ) (β : V → ℝ)
    (x : V → EuclideanSpace ℝ (Fin dNode))
    (m : V → Ω → EuclideanSpace ℝ (Fin dHidden)) {n : Ω → EuclideanSpace ℝ (Fin dHidden)}
    (hn_law : HasLaw n
      (multivariateGaussian 0 (net.σSq v • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ))) P)
    {k : Fin K} (hk : 0 < k.1) :
    HasLaw (fun ω ↦ aircompTrainingAgg gnn net embed v hv C β x (fun u ↦ m u ω) (n ω) k)
      (multivariateGaussian (aggMessage gnn embed x k v)
        ((net.σSq v / minNeighborPower net v hv) •
          (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ))) P := by
  let c : ℝ := (Real.sqrt (minNeighborPower net v hv))⁻¹
  have hpsd : (net.σSq v • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (net.hσ v).le
  have hmap := TauCeti.Probability.map_add_smul_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin dHidden)) hpsd (aggMessage gnn embed x k v) c
  simp only [smul_zero, add_zero] at hmap
  have hf : HasLaw (fun z : EuclideanSpace ℝ (Fin dHidden) ↦ aggMessage gnn embed x k v + c • z)
      (multivariateGaussian (aggMessage gnn embed x k v)
        (c ^ 2 • (net.σSq v • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ))))
      (multivariateGaussian 0 (net.σSq v • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ))) :=
    ⟨(by fun_prop : Measurable _).aemeasurable, hmap⟩
  have hcomp := hf.fun_comp hn_law
  have hcov :
      c ^ 2 • (net.σSq v • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ)) =
        (net.σSq v / minNeighborPower net v hv) •
          (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ) := by
    rw [smul_smul, show c ^ 2 = (minNeighborPower net v hv)⁻¹ by
      dsimp [c]
      rw [inv_pow, Real.sq_sqrt (minNeighborPower_pos net v hv).le], div_eq_mul_inv, mul_comm]
  have hfn : (fun ω ↦ aggMessage gnn embed x k v + c • n ω) =
      fun ω ↦ aircompTrainingAgg gnn net embed v hv C β x (fun u ↦ m u ω) (n ω) k := by
    funext ω
    exact (aircompTrainingAgg_succ gnn net embed v hv C β x (fun u ↦ m u ω) (n ω) hk).symm
  rwa [hcov, hfn] at hcomp

/-- Unbiased Bochner expectation of subsequent layers (`0 < k.1`) of `(22)`. -/
theorem integral_aircompTrainingAgg_succ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (gnn : WirelessGNN G K dNode dEdge dHidden) (net : WirelessNetwork G)
    (embed : EuclideanSpace ℝ (Fin dNode) → EuclideanSpace ℝ (Fin dHidden))
    (v : V) (hv : (inNeighborFinset G v).Nonempty) (C : ℝ) (β : V → ℝ)
    (x : V → EuclideanSpace ℝ (Fin dNode))
    (m : V → Ω → EuclideanSpace ℝ (Fin dHidden)) {n : Ω → EuclideanSpace ℝ (Fin dHidden)}
    (hn_law : HasLaw n
      (multivariateGaussian 0 (net.σSq v • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ))) P)
    {k : Fin K} (hk : 0 < k.1) :
    ∫ ω, aircompTrainingAgg gnn net embed v hv C β x (fun u ↦ m u ω) (n ω) k ∂P =
      aggMessage gnn embed x k v :=
  TauCeti.Probability.integral_of_hasLaw_multivariateGaussian
    (hasLaw_aircompTrainingAgg_succ gnn net embed v hv C β x m hn_law hk)

/-- Noise covariance matrix of subsequent layers (`0 < k.1`) of `(22)`. -/
theorem covMatrix_aircompTrainingAgg_succ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (gnn : WirelessGNN G K dNode dEdge dHidden) (net : WirelessNetwork G)
    (embed : EuclideanSpace ℝ (Fin dNode) → EuclideanSpace ℝ (Fin dHidden))
    (v : V) (hv : (inNeighborFinset G v).Nonempty) (C : ℝ) (β : V → ℝ)
    (x : V → EuclideanSpace ℝ (Fin dNode))
    (m : V → Ω → EuclideanSpace ℝ (Fin dHidden)) {n : Ω → EuclideanSpace ℝ (Fin dHidden)}
    (hn_law : HasLaw n
      (multivariateGaussian 0 (net.σSq v • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ))) P)
    {k : Fin K} (hk : 0 < k.1) :
    TauCeti.covMatrix
      (P.map (fun ω ↦
        aircompTrainingAgg gnn net embed v hv C β x (fun u ↦ m u ω) (n ω) k)) =
      (net.σSq v / minNeighborPower net v hv) •
        (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ) := by
  have hlaw := hasLaw_aircompTrainingAgg_succ gnn net embed v hv C β x m hn_law hk
  have hpsd :
      ((net.σSq v / minNeighborPower net v hv) •
        (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul
      (div_nonneg (net.hσ v).le (minNeighborPower_pos net v hv).le)
  rw [hlaw.map_eq, TauCeti.Probability.covMatrix_multivariateGaussian _ hpsd]

end TrainingForward

/-! ### 3. Sum-Rate Maximization Graphical Model (`Section 7.1`, `(30)`) -/

section SumRateModel

/-- Complete interference graph on `N` mutually interfering D2D pairs (`Fig. 5(b)`). -/
abbrev d2dInterferenceGraph (N : ℕ) : Digraph (Fin N) :=
  simpleGraphToDigraph (⊤ : SimpleGraph (Fin N))

/-- Definitional equality `d2dInterferenceGraph N = simpleGraphToDigraph ⊤`. -/
lemma d2dInterferenceGraph_eq_simpleGraphToDigraph (N : ℕ) :
    d2dInterferenceGraph N = simpleGraphToDigraph (⊤ : SimpleGraph (Fin N)) := by rfl

/-- Adjacency characterization in `d2dInterferenceGraph N`: distinct D2D pairs interfere. -/
lemma d2dInterferenceGraph_adj_iff {N : ℕ} (i j : Fin N) :
    (d2dInterferenceGraph N).Adj i j ↔ i ≠ j := SimpleGraph.top_adj i j

/-- Nonemptiness of every neighborhood in `d2dInterferenceGraph N` whenever `2 ≤ N`. -/
theorem d2dInterferenceGraph_neighborFinset_nonempty {N : ℕ} (hN : 2 ≤ N) (v : Fin N) :
    (inNeighborFinset (d2dInterferenceGraph N) v).Nonempty := by
  by_cases hv : v.1 = 0
  · refine ⟨⟨1, by omega⟩, ?_⟩
    rw [mem_inNeighborFinset, d2dInterferenceGraph_adj_iff]
    intro heq
    have h0 := congrArg Fin.val heq
    dsimp at h0
    omega
  · refine ⟨⟨0, by omega⟩, ?_⟩
    rw [mem_inNeighborFinset, d2dInterferenceGraph_adj_iff]
    intro heq
    have h0 := congrArg Fin.val heq
    dsimp at h0
    exact hv h0.symm

/-- Signal-to-interference-plus-noise ratio `SINR_i` (`Section 7.1`, `main.tex:705`) for D2D
receiver `i` with channel matrix `g j i` (transmitter `j` to receiver `i`), noise variances
`σSq i`, and transmit powers `p i`. -/
def d2dSINR {N : ℕ} (g : Fin N → Fin N → ℂ) (σSq p : Fin N → ℝ) (i : Fin N) : ℝ :=
  ‖g i i‖ ^ 2 * p i / ((∑ j ∈ Finset.univ.erase i, ‖g j i‖ ^ 2 * p j) + σSq i)

/-- Definitional equation for `d2dSINR`. -/
lemma d2dSINR_def {N : ℕ} (g : Fin N → Fin N → ℂ) (σSq p : Fin N → ℝ) (i : Fin N) :
    d2dSINR g σSq p i =
      ‖g i i‖ ^ 2 * p i / ((∑ j ∈ Finset.univ.erase i, ‖g j i‖ ^ 2 * p j) + σSq i) := by
  rfl

/-- Nonnegativity of `d2dSINR` under nonnegative powers and positive noise variances. -/
theorem d2dSINR_nonneg {N : ℕ} (g : Fin N → Fin N → ℂ) {σSq p : Fin N → ℝ}
    (hσ : ∀ i, 0 < σSq i) (hp : ∀ i, 0 ≤ p i) (i : Fin N) :
    0 ≤ d2dSINR g σSq p i := by
  rw [d2dSINR_def]
  have hnum : 0 ≤ ‖g i i‖ ^ 2 * p i := mul_nonneg (sq_nonneg _) (hp i)
  have hinter : 0 ≤ ∑ j ∈ Finset.univ.erase i, ‖g j i‖ ^ 2 * p j :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _) (hp j)
  exact div_nonneg hnum (by linarith [hσ i])

/-- Sum-rate objective `∑ i, log (1 + SINR_i)` (`Section 7.1`, `(30)`). -/
def d2dSumRate {N : ℕ} (g : Fin N → Fin N → ℂ) (σSq p : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, Real.log (1 + d2dSINR g σSq p i)

/-- Definitional equation for `d2dSumRate`. -/
lemma d2dSumRate_def {N : ℕ} (g : Fin N → Fin N → ℂ) (σSq p : Fin N → ℝ) :
    d2dSumRate g σSq p = ∑ i : Fin N, Real.log (1 + d2dSINR g σSq p i) := by rfl

/-- Nonnegativity of `d2dSumRate` under nonnegative powers and positive noise variances. -/
theorem d2dSumRate_nonneg {N : ℕ} (g : Fin N → Fin N → ℂ) {σSq p : Fin N → ℝ}
    (hσ : ∀ i, 0 < σSq i) (hp : ∀ i, 0 ≤ p i) :
    0 ≤ d2dSumRate g σSq p := by
  rw [d2dSumRate_def]
  refine Finset.sum_nonneg fun i _ ↦ Real.log_nonneg ?_
  linarith [d2dSINR_nonneg g hσ hp i]

/-- Explicit non-degenerate intended-domain witness for `N = 3` mutually interfering D2D pairs
(`Section 7.1`, `Fig. 5`), with heterogeneous channel gains, transmit powers `P u = u + 1`, noise
variance `σSq = 1`, privacy budget `εStar = 1 / 2`, `δ = 1 / 4`, and non-constant unit-norm
first-layer message `fM1Norm`: verifies `d2dSumRate > 0`, `AircompFeasible`,
`PrivacyLimitedRegion`, and `theorem1_aircomp_targetBudget` jointly hold. -/
theorem exists_intended_d2d_aircomp_network :
    ∃ (net : WirelessNetwork (d2dInterferenceGraph 3))
      (gnn : WirelessGNN (d2dInterferenceGraph 3) 2 2 2 2),
      (∀ v : Fin 3, net.εStar v = 1 / 2) ∧
      net.δ = 1 / 4 ∧
      0 < d2dSumRate net.g net.σSq (fun _ ↦ 1) ∧
      ∀ (v : Fin 3) (hv : (inNeighborFinset (d2dInterferenceGraph 3) v).Nonempty),
        AircompFeasible net v (optimalAlignedAmp net v hv)
          (optimalAlpha net v hv) (optimalBeta net v hv) ∧
        PrivacyLimitedRegion net v hv (optimalAircompSNR net v hv) (net.εStar v) ∧
        ∀ {x x' : Fin 3 → EuclideanSpace ℝ (Fin 2)}, ClientAdjacent x x' →
          IsApproxIndistinguishable (net.εStar v) net.δ
            (multivariateGaussian
              (aircompReceivedFirstMean gnn net (optimalAlpha net v hv) v x)
              (aircompNoiseVariance net (optimalBeta net v hv) v •
                (1 : Matrix (Fin 2) (Fin 2) ℝ)))
            (multivariateGaussian
              (aircompReceivedFirstMean gnn net (optimalAlpha net v hv) v x')
              (aircompNoiseVariance net (optimalBeta net v hv) v •
                (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
  let g0 : Fin 3 → Fin 3 → ℂ := fun u v ↦
    ((u.1 + 1 : ℝ) : ℂ) + ((v.1 + 1 : ℝ) : ℂ) * Complex.I
  have hg0_re : ∀ u v : Fin 3, (g0 u v).re = u.1 + 1 := by
    intro u v
    simp only [g0, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.I_im, mul_one, sub_zero, add_zero]
  have hg0_im : ∀ u v : Fin 3, (g0 u v).im = v.1 + 1 := by
    intro u v
    simp only [g0, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, mul_zero, Complex.I_im, mul_one, add_zero, zero_add]
  have hg0_ne : ∀ u v : Fin 3, g0 u v ≠ 0 := by
    intro u v h
    have hre := congrArg Complex.re h
    rw [hg0_re u v, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) u.1]
  let net : WirelessNetwork (d2dInterferenceGraph 3) :=
    { g := g0
      P := fun u ↦ (u.1 + 1 : ℝ)
      σSq := fun _ ↦ 1
      εStar := fun _ ↦ 1 / 2
      δ := 1 / 4
      hP := fun u ↦ by linarith [Nat.cast_nonneg (α := ℝ) u.1]
      hg := fun u v _ ↦ hg0_ne u v
      hσ := fun _ ↦ one_pos
      hε := fun _ ↦ by norm_num
      hδ_pos := by norm_num
      hδ_le := by norm_num }
  let gnn : WirelessGNN (d2dInterferenceGraph 3) 2 2 2 2 :=
    { layers := fun _ ↦ ⟨fun h e ↦ h + e, fun h hhat ↦ h + hhat⟩
      edgeFeat := fun u v ↦ WithLp.toLp 2 ![‖g0 u v‖, ‖g0 v u‖]
      fM1Norm := fun x ef ↦ WithLp.toLp 2 ![Real.cos (x 0 + ef 0), Real.sin (x 0 + ef 0)]
      hNorm := fun x ef ↦ by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        change Real.sqrt
          (‖Real.cos (x 0 + ef 0)‖ ^ 2 + ‖Real.sin (x 0 + ef 0)‖ ^ 2) = 1
        simp only [Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq, Real.sqrt_one] }
  have hlog5 : 1 / 2 < Real.log 5 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have hinv : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2))⁻¹ := by
      have h := Real.add_one_le_exp (-(1 / 2 : ℝ))
      rw [Real.exp_neg] at h
      linarith
    have hexp_le : Real.exp (1 / 2) ≤ 2 := by
      have hpos : 0 < Real.exp (1 / 2) := Real.exp_pos _
      rw [← inv_le_inv₀ (by norm_num) hpos]
      simpa using hinv
    linarith
  have hrate_pos : 0 < d2dSumRate net.g net.σSq (fun _ ↦ 1) := by
    rw [d2dSumRate_def]
    refine Finset.sum_pos (fun i _ ↦ Real.log_pos ?_) Finset.univ_nonempty
    have hsinr : 0 < d2dSINR net.g net.σSq (fun _ ↦ 1) i := by
      rw [d2dSINR_def]
      have hnum : 0 < ‖net.g i i‖ ^ 2 * 1 :=
        mul_pos (sq_pos_of_pos (norm_pos_iff.mpr (hg0_ne i i))) one_pos
      have hinter : 0 ≤ ∑ j ∈ Finset.univ.erase i, ‖net.g j i‖ ^ 2 * (1 : ℝ) :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _) zero_le_one
      exact div_pos hnum (by linarith [net.hσ i])
    linarith
  refine ⟨net, gnn, fun _ ↦ rfl, rfl, hrate_pos, fun v hv ↦ ?_⟩
  have hfeas := aircompFeasible_optimal net v hv
  have hsnr := aircompSNR_optimal_eq net v hv
  have hnorm_ge : ∀ u : Fin 3, 2 ≤ ‖net.g u v‖ ^ 2 := by
    intro u
    have hre : 1 ≤ (net.g u v).re := by
      change 1 ≤ (g0 u v).re
      rw [hg0_re]
      linarith [Nat.cast_nonneg (α := ℝ) u.1]
    have him : 1 ≤ (net.g u v).im := by
      change 1 ≤ (g0 u v).im
      rw [hg0_im]
      linarith [Nat.cast_nonneg (α := ℝ) v.1]
    have hsq : ‖net.g u v‖ ^ 2 = (net.g u v).re ^ 2 + (net.g u v).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    nlinarith
  have hmin_ge : 2 ≤ minNeighborPower net v hv := by
    rw [minNeighborPower_def, Finset.le_inf'_iff]
    intro u _
    rw [receivedPower_def]
    have hPu : 1 ≤ net.P u := by
      change 1 ≤ (u.1 + 1 : ℝ)
      linarith [Nat.cast_nonneg (α := ℝ) u.1]
    nlinarith [hnorm_ge u]
  have hthr_ge : net.εStar v ≤ epsThresholdZero net v hv := by
    have hlog_eq : 1.25 / net.δ = (5 : ℝ) := by
      change 1.25 / (1 / 4 : ℝ) = 5
      norm_num
    have hsq : (1 / 2 : ℝ) ^ 2 ≤ epsThresholdZero net v hv ^ 2 := by
      rw [epsThresholdZero_sq_local, hlog_eq]
      change (1 / 2 : ℝ) ^ 2 ≤ 8 * Real.log 5 * minNeighborPower net v hv / 1
      rw [div_one]
      nlinarith
    have heq : net.εStar v = 1 / 2 := rfl
    rw [heq, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← Real.sqrt_sq (epsThresholdZero_pos net v hv).le]
    exact Real.sqrt_le_sqrt hsq
  have hpriv_lim : PrivacyLimitedRegion net v hv (optimalAircompSNR net v hv) (net.εStar v) := by
    refine ⟨⟨net.hε v, ?_, ?_⟩, hthr_ge⟩
    · rw [← hsnr, aircompSNR_def]
      exact div_nonneg (sq_nonneg _)
        (aircompNoiseVariance_pos net fun u hu ↦ (hfeas.2.2.1 u hu).2.2.1).le
    · rw [aircompTradeoffFn_at_εStar]
  refine ⟨hfeas, hpriv_lim, fun hadj ↦ ?_⟩
  rcases hfeas with ⟨hC, halign, hbounds, hpriv⟩
  exact theorem1_aircomp_targetBudget gnn net hC halign
    (fun u hu ↦ (hbounds u hu).2.2.1) hpriv (by change (1 / 2 : ℝ) ≤ 1; norm_num) hadj

end SumRateModel

end Papers.arxiv_2208_06963
