module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ahmed S. Alahmed, Lang Tong, Qing Zhao,
"Co-Optimizing Distributed Energy Resources in Linear Complexity under Net Energy Metering",
arXiv:2208.09781 (v5), https://arxiv.org/abs/2208.09781 (DOI: 10.1109/TSTE.2024.3417249).
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md.
-/

public import Papers.arxiv_2208_09781.Prosumer

import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.Integral
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Battery Storage Degradation and Grid Co-Optimization Benefits

This module formalizes Appendix D (`appendixD_v7.tex`, incorporating linear battery storage
degradation costs and proving multi-stage stochastic MDP optimality) and Appendix E
(`appendixC_v7.tex`, grid reverse power flow reduction and utility avoided-cost / net-cost
comparisons across customer DER classes) of Ahmed S. Alahmed, Lang Tong, and Qing Zhao,
*Co-Optimizing Distributed Energy Resources in Linear Complexity under Net Energy Metering*
(`arXiv:2208.09781v5`). The Section V (`num_v7.tex`) 24-hour ToU Tesla Powerwall 2 benchmark lives
in `Papers.arxiv_2208_09781.PowerwallBenchmark`.

## Main declarations

- **Appendix D storage degradation model and algebraic reformulation**: `degradationPrice`,
  `degradationPrice_nonneg`, `degradationPrice_pos`, `degradationCost`,
  `degradationCost_eq_mul_abs`, `degradationCost_nonneg`, `degradeStageReward`,
  `stageDegradeObjective`, `stageDegradeObjective_eq_effective_rates`,
  `horizon_noDegrade_objective_telescoping`, `horizon_degrade_objective_telescoping`,
  `horizon_degrade_objective_eq_effective_rates_sum`.
- **Modified sandwiched salvage value and 7-zone degradation-aware optimal policy**:
  `DegradeSandwichedSalvage`, `degrade_charge_rate_le_discharge_rate`,
  `degradeSandwichedSalvage_iff_of_eff`, `sandwichedSalvage_of_degradeSandwichedSalvage`,
  `degradeSigmaPlus`, `degradeSigmaMinus`, `degradeSigmaPlusO`, `degradeSigmaMinusO`,
  `thm_Degrade_threshold_order`, `antitone_degradeSigmaPlusO_chi`,
  `monotone_degradeSigmaMinusO_chi`, `degradeOptNetConsumption`, `degradeOptStorageControl`,
  `degradeOptTotalConsumption`, `degradeOptDeviceConsumption`,
  `degradeOptDeviceConsumption_mem_consumptionSet`, `degradeOptStorageControl_mem_Icc`,
  `netConsumption_degradeOptDeviceConsumption`, `thm_Degrade_maximizes_stageDegradeObjective`,
  `thm_Degrade_unique_maximizer`.
- **Multi-stage degradation MDP Bellman optimality**: `degradeBellmanValue`,
  `degradePolicyValue`, `degradeOptPolicy`, `degradeBellmanValue_eq_terminalSalvage_add_eff`,
  `degradeBellmanValue_prop_MVoS_shift`, `thm_Degrade_policyValue_eq_degradeBellmanValue`,
  `thm_Degrade_optimal_mdp_policy`.
- **Appendix E grid reverse power flow and utility net cost benefits**: `reversePowerFlow`,
  `antitone_reversePowerFlow`, `passiveDGNetConsumption`, `activeDGNetConsumption`,
  `passiveSDGNetConsumption`, `activeDG_netZeroZone_subset_activeSDG`,
  `passiveSDG_netZeroZone_subset_activeSDG`, `activeDG_netZero_on_zone`,
  `passiveSDG_netZero_on_zone`, `activeSDG_netZero_on_zone`, `rpf_reduction_pointwise`,
  `monotone_rpf_activeDG_piMinus`, `monotone_rpf_activeSDG_piMinus`, `billSavings`,
  `utilityNetCost`, `utilityNetCost_activeDG_le_passiveDG`,
  `utilityNetCost_activeSDG_le_on_netZeroZone`, `utilityNetCost_activeSDG_le_of_pv_surplus`,
  `utilityNetCost_noPV_shift_pos`.

## Source correspondence

- `appendixD_v7.tex` (Appendix D, Incorporating Storage Degradation):
  - Linearized degradation price and stage cost: `degradationPrice`, `degradationPrice_nonneg`,
    `degradationPrice_pos`, `degradationCost`, `degradationCost_eq_mul_abs`,
    `degradationCost_nonneg`.
  - Telescoping horizon reformulation, modified sandwiched salvage condition, 7-zone policy with
    effective charging rate $\gamma \tau - \chi$ and discharging rate $\gamma / \rho + \chi$, and
    multi-stage MDP generalization: `horizon_noDegrade_objective_telescoping`, `degradeStageReward`,
    `stageDegradeObjective`, `stageDegradeObjective_eq_effective_rates`,
    `horizon_degrade_objective_telescoping`, `DegradeSandwichedSalvage`,
    `degrade_charge_rate_le_discharge_rate`, `degradeSigmaPlus`, `degradeSigmaMinus`,
    `degradeSigmaPlusO`, `degradeSigmaMinusO`, `degradeOptNetConsumption`,
    `degradeOptStorageControl`, `degradeOptDeviceConsumption`,
    `thm_Degrade_maximizes_stageDegradeObjective`, `thm_Degrade_unique_maximizer`,
    `degradeBellmanValue`, `degradePolicyValue`, `degradeOptPolicy`,
    `degradeBellmanValue_eq_terminalSalvage_add_eff`, `degradeBellmanValue_prop_MVoS_shift`,
    `thm_Degrade_policyValue_eq_degradeBellmanValue`, `thm_Degrade_optimal_mdp_policy`.
- `appendixC_v7.tex` (Appendix E, Benefits of Co-optimization):
  - Reverse power flow across Passive DG, Active DG, Passive SDG, and Active SDG:
    `reversePowerFlow`, `passiveDGNetConsumption`, `activeDGNetConsumption`,
    `passiveSDGNetConsumption`, `activeDG_netZeroZone_subset_activeSDG`,
    `passiveSDG_netZeroZone_subset_activeSDG`, `rpf_reduction_pointwise`,
    `monotone_rpf_activeDG_piMinus`, `monotone_rpf_activeSDG_piMinus`.
  - Customer bill savings and utility net cost: `billSavings`, `utilityNetCost`,
    `utilityNetCost_activeDG_le_passiveDG`, `utilityNetCost_activeSDG_le_on_netZeroZone`,
    `utilityNetCost_activeSDG_le_of_pv_surplus`, `utilityNetCost_noPV_shift_pos`.
-/

public section

namespace Papers.arxiv_2208_09781

open MeasureTheory ProbabilityTheory

/-! ### Appendix D: Linearized Battery Degradation Cost and Horizon Reformulation -/

/-- Linearized battery degradation price $\chi := \chi_B / (2 N (\overline{s} - \underline{s}))$
from cell replacement price $\chi_B$, cycle count $N$, and SoC window
$[\underline{s}, \overline{s}]$. -/
noncomputable def degradationPrice (chiB N sUnder sOver : ℝ) : ℝ :=
  chiB / (2 * N * (sOver - sUnder))

theorem degradationPrice_def (chiB N sUnder sOver : ℝ) :
    degradationPrice chiB N sUnder sOver = chiB / (2 * N * (sOver - sUnder)) := by rfl

/-- When $\chi_B \ge 0$, $N > 0$, and $\underline{s} < \overline{s}$, `degradationPrice` is
non-negative. -/
theorem degradationPrice_nonneg {chiB N sUnder sOver : ℝ}
    (hchiB : 0 ≤ chiB) (hN : 0 < N) (hs : sUnder < sOver) :
    0 ≤ degradationPrice chiB N sUnder sOver := by
  rw [degradationPrice_def]
  exact div_nonneg hchiB (le_of_lt (mul_pos (mul_pos zero_lt_two hN) (sub_pos.mpr hs)))

/-- When $\chi_B > 0$, $N > 0$, and $\underline{s} < \overline{s}$, `degradationPrice` is
strictly positive. -/
theorem degradationPrice_pos {chiB N sUnder sOver : ℝ}
    (hchiB : 0 < chiB) (hN : 0 < N) (hs : sUnder < sOver) :
    0 < degradationPrice chiB N sUnder sOver := by
  rw [degradationPrice_def]
  exact div_pos hchiB (mul_pos (mul_pos zero_lt_two hN) (sub_pos.mpr hs))

/-- Single-stage battery degradation cost $C(e) := \chi \cdot ([e]^+ + [e]^-)$. -/
def degradationCost (chi e : ℝ) : ℝ := chi * (posPart e + negPart e)

theorem degradationCost_def (chi e : ℝ) :
    degradationCost chi e = chi * (posPart e + negPart e) := by rfl

/-- Stage degradation cost equals $\chi |e|$ for every storage action $e \in \mathbb{R}$. -/
theorem degradationCost_eq_mul_abs (chi e : ℝ) : degradationCost chi e = chi * |e| := by
  rw [degradationCost_def, posPart_add_negPart]

@[simp]
theorem degradationCost_zero_right (chi : ℝ) : degradationCost chi 0 = 0 := by
  rw [degradationCost_eq_mul_abs, abs_zero, mul_zero]

@[simp]
theorem degradationCost_zero_left (e : ℝ) : degradationCost 0 e = 0 := by
  rw [degradationCost_def, zero_mul]

/-- For $\chi \ge 0$, `degradationCost chi e` is non-negative for every $e \in \mathbb{R}$. -/
theorem degradationCost_nonneg {chi : ℝ} (hchi : 0 ≤ chi) (e : ℝ) :
    0 ≤ degradationCost chi e := by
  rw [degradationCost_eq_mul_abs]; exact mul_nonneg hchi (abs_nonneg e)

/-- Degradation-adjusted MDP stage reward: equals $S_{\pi_t}^{\mathrm{NEM}}(u_t; g_t) - C_t(e_t)$
for $t < T$, and the terminal salvage value $\gamma (s_T - s_0)$ at $t = T$. -/
def degradeStageReward {T K : ℕ} (U : Fin T → Fin K → ℝ → ℝ) (piPlus piMinus : Fin T → ℝ)
    (gamma chi s0 : ℝ) (t : Fin (T + 1)) (s g : ℝ) (u : (Fin K → ℝ) × ℝ) : ℝ :=
  Fin.lastCases (terminalSalvage gamma s s0)
    (fun i ↦ prosumerSurplus (U i) (piPlus i) (piMinus i) 0 u.1 u.2 g -
      degradationCost chi u.2) t

theorem degradeStageReward_def {T K : ℕ} (U : Fin T → Fin K → ℝ → ℝ)
    (piPlus piMinus : Fin T → ℝ) (gamma chi s0 : ℝ) (t : Fin (T + 1)) (s g : ℝ)
    (u : (Fin K → ℝ) × ℝ) :
    degradeStageReward U piPlus piMinus gamma chi s0 t s g u =
      Fin.lastCases (terminalSalvage gamma s s0)
        (fun i ↦ prosumerSurplus (U i) (piPlus i) (piMinus i) 0 u.1 u.2 g -
          degradationCost chi u.2) t := by rfl

@[simp]
theorem degradeStageReward_last {T K : ℕ} (U : Fin T → Fin K → ℝ → ℝ)
    (piPlus piMinus : Fin T → ℝ) (gamma chi s0 s g : ℝ) (u : (Fin K → ℝ) × ℝ) :
    degradeStageReward U piPlus piMinus gamma chi s0 (Fin.last T) s g u =
      terminalSalvage gamma s s0 := by simp [degradeStageReward]

@[simp]
theorem degradeStageReward_castSucc {T K : ℕ} (U : Fin T → Fin K → ℝ → ℝ)
    (piPlus piMinus : Fin T → ℝ) (gamma chi s0 : ℝ) (t : Fin T) (s g : ℝ)
    (u : (Fin K → ℝ) × ℝ) :
    degradeStageReward U piPlus piMinus gamma chi s0 t.castSucc s g u =
      prosumerSurplus (U t) (piPlus t) (piMinus t) 0 u.1 u.2 g - degradationCost chi u.2 := by
  simp [degradeStageReward]

/-- Degradation-adjusted single-stage co-optimization objective
$S_\pi^{\mathrm{NEM}}(d, e; g) - C(e) + \gamma (\tau [e]^+ - [e]^- / \rho)$. -/
noncomputable def stageDegradeObjective {K : ℕ} (U : Fin K → ℝ → ℝ)
    (piPlus piMinus tau rho gamma chi : ℝ) (d : Fin K → ℝ) (e g : ℝ) : ℝ :=
  prosumerSurplus U piPlus piMinus 0 d e g - degradationCost chi e + gamma * socDelta tau rho e

theorem stageDegradeObjective_def {K : ℕ} (U : Fin K → ℝ → ℝ)
    (piPlus piMinus tau rho gamma chi : ℝ) (d : Fin K → ℝ) (e g : ℝ) :
    stageDegradeObjective U piPlus piMinus tau rho gamma chi d e g =
      prosumerSurplus U piPlus piMinus 0 d e g - degradationCost chi e +
        gamma * socDelta tau rho e := by rfl

/-- `stageDegradeObjective` equals `stageCooptObjective` minus `degradationCost`. -/
theorem stageDegradeObjective_eq_stageCooptObjective_sub {K : ℕ} (U : Fin K → ℝ → ℝ)
    (piPlus piMinus tau rho gamma chi : ℝ) (d : Fin K → ℝ) (e g : ℝ) :
    stageDegradeObjective U piPlus piMinus tau rho gamma chi d e g =
      stageCooptObjective U piPlus piMinus tau rho gamma d e g - degradationCost chi e := by
  rw [stageDegradeObjective_def, stageCooptObjective_def]; ring

@[simp]
theorem stageDegradeObjective_zero_chi {K : ℕ} (U : Fin K → ℝ → ℝ)
    (piPlus piMinus tau rho gamma : ℝ) (d : Fin K → ℝ) (e g : ℝ) :
    stageDegradeObjective U piPlus piMinus tau rho gamma 0 d e g =
      stageCooptObjective U piPlus piMinus tau rho gamma d e g := by
  rw [stageDegradeObjective_eq_stageCooptObjective_sub, degradationCost_zero_left, sub_zero]

/-- Algebraic stage reformulation absorbing linear battery degradation into the effective charging
salvage rate $\gamma \tau - \chi$ and discharging loss rate $\gamma / \rho + \chi$. -/
theorem stageDegradeObjective_eq_effective_rates {K : ℕ} (U : Fin K → ℝ → ℝ)
    (piPlus piMinus tau rho gamma chi : ℝ) (d : Fin K → ℝ) (e g : ℝ) :
    stageDegradeObjective U piPlus piMinus tau rho gamma chi d e g =
      prosumerSurplus U piPlus piMinus 0 d e g +
        (gamma * tau - chi) * posPart e - (gamma / rho + chi) * negPart e := by
  rw [stageDegradeObjective_def, degradationCost_def, socDelta_def]; ring

/-- Horizon telescoping identity without degradation: terminal salvage plus cumulative stage surplus
equals the sum of stage terms with charging gain $\gamma \tau$ and discharging loss $\gamma / \rho$.
-/
theorem horizon_noDegrade_objective_telescoping {T K : ℕ} (U : Fin T → Fin K → ℝ → ℝ)
    (piPlus piMinus : Fin T → ℝ) (tau rho gamma s0 : ℝ)
    (d : Fin T → Fin K → ℝ) (e g : Fin T → ℝ) :
    terminalSalvage gamma (socTrajectory T tau rho s0 e (Fin.last T)) s0 +
        ∑ t : Fin T, prosumerSurplus (U t) (piPlus t) (piMinus t) 0 (d t) (e t) (g t) =
      ∑ t : Fin T, (gamma * tau * posPart (e t) - (gamma / rho) * negPart (e t) +
        prosumerSurplus (U t) (piPlus t) (piMinus t) 0 (d t) (e t) (g t)) := by
  rw [terminalSalvage_def, socTrajectory_last_sub_init, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [socDelta_def]; ring

/-- Horizon telescoping identity with storage degradation: terminal salvage plus cumulative
degradation-adjusted surplus equals the sum of `stageDegradeObjective` across all $T$ stages. -/
theorem horizon_degrade_objective_telescoping {T K : ℕ} (U : Fin T → Fin K → ℝ → ℝ)
    (piPlus piMinus : Fin T → ℝ) (tau rho gamma chi s0 : ℝ)
    (d : Fin T → Fin K → ℝ) (e g : Fin T → ℝ) :
    terminalSalvage gamma (socTrajectory T tau rho s0 e (Fin.last T)) s0 +
        ∑ t : Fin T, (prosumerSurplus (U t) (piPlus t) (piMinus t) 0 (d t) (e t) (g t) -
          degradationCost chi (e t)) =
      ∑ t : Fin T, stageDegradeObjective (U t) (piPlus t) (piMinus t) tau rho gamma chi
        (d t) (e t) (g t) := by
  rw [terminalSalvage_def, socTrajectory_last_sub_init, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [stageDegradeObjective_def]; ring

/-- Explicit effective-rate horizon reformulation: terminal salvage plus cumulative
degradation-adjusted surplus equals $\sum_{t=0}^{T-1} \big((\gamma \tau - \chi)[e_t]^+ -
(\gamma/\rho + \chi)[e_t]^- + S_{\pi_t}^{\mathrm{NEM}}(d_t, e_t; g_t)\big)$. -/
theorem horizon_degrade_objective_eq_effective_rates_sum {T K : ℕ} (U : Fin T → Fin K → ℝ → ℝ)
    (piPlus piMinus : Fin T → ℝ) (tau rho gamma chi s0 : ℝ)
    (d : Fin T → Fin K → ℝ) (e g : Fin T → ℝ) :
    terminalSalvage gamma (socTrajectory T tau rho s0 e (Fin.last T)) s0 +
        ∑ t : Fin T, (prosumerSurplus (U t) (piPlus t) (piMinus t) 0 (d t) (e t) (g t) -
          degradationCost chi (e t)) =
      ∑ t : Fin T, ((gamma * tau - chi) * posPart (e t) - (gamma / rho + chi) * negPart (e t) +
        prosumerSurplus (U t) (piPlus t) (piMinus t) 0 (d t) (e t) (g t)) := by
  rw [horizon_degrade_objective_telescoping]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [stageDegradeObjective_eq_effective_rates]; ring

/-! ### Modified Sandwiched Salvage Condition and 7-Zone Degradation-Aware Policy -/

/-- Degradation-modified sandwiched salvage value condition:
$\pi^- \le \gamma \tau - \chi \le \gamma / \rho + \chi \le \pi^+$. -/
def DegradeSandwichedSalvage (piPlus piMinus tau rho gamma chi : ℝ) : Prop :=
  piMinus ≤ gamma * tau - chi ∧ gamma * tau - chi ≤ gamma / rho + chi ∧ gamma / rho + chi ≤ piPlus

theorem degradeSandwichedSalvage_def (piPlus piMinus tau rho gamma chi : ℝ) :
    DegradeSandwichedSalvage piPlus piMinus tau rho gamma chi ↔
      piMinus ≤ gamma * tau - chi ∧ gamma * tau - chi ≤ gamma / rho + chi ∧
        gamma / rho + chi ≤ piPlus := by rfl

/-- For $\tau, \rho \in (0, 1]$, $\gamma \ge 0$, and $\chi \ge 0$, the effective charging gain never
exceeds the effective discharging loss: $\gamma \tau - \chi \le \gamma / \rho + \chi$. -/
theorem degrade_charge_rate_le_discharge_rate {tau rho gamma chi : ℝ}
    (htau0 : 0 < tau) (htau1 : tau ≤ 1) (hrho0 : 0 < rho) (hrho1 : rho ≤ 1)
    (hgamma : 0 ≤ gamma) (hchi : 0 ≤ chi) :
    gamma * tau - chi ≤ gamma / rho + chi := by
  linarith [tau_mul_gamma_le_gamma_div_rho htau0 htau1 hrho0 hrho1 hgamma]

/-- Under $\tau, \rho \in (0, 1]$, $\gamma \ge 0$, and $\chi \ge 0$, `DegradeSandwichedSalvage`
reduces to $\pi^- \le \gamma \tau - \chi$ and $\gamma / \rho + \chi \le \pi^+$. -/
theorem degradeSandwichedSalvage_iff_of_eff {piPlus piMinus tau rho gamma chi : ℝ}
    (htau0 : 0 < tau) (htau1 : tau ≤ 1) (hrho0 : 0 < rho) (hrho1 : rho ≤ 1)
    (hgamma : 0 ≤ gamma) (hchi : 0 ≤ chi) :
    DegradeSandwichedSalvage piPlus piMinus tau rho gamma chi ↔
      piMinus ≤ gamma * tau - chi ∧ gamma / rho + chi ≤ piPlus := by
  rw [degradeSandwichedSalvage_def]
  have hmid := degrade_charge_rate_le_discharge_rate htau0 htau1 hrho0 hrho1 hgamma hchi
  exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hmid, h.2⟩⟩

/-- When $\chi \ge 0$ and $\tau, \rho > 0$, `DegradeSandwichedSalvage` implies `SandwichedSalvage`.
-/
theorem sandwichedSalvage_of_degradeSandwichedSalvage {piPlus piMinus tau rho gamma chi : ℝ}
    (htau : 0 < tau) (hrho : 0 < rho) (hchi : 0 ≤ chi)
    (hDeg : DegradeSandwichedSalvage piPlus piMinus tau rho gamma chi) :
    SandwichedSalvage piPlus piMinus tau rho gamma := by
  rw [sandwichedSalvage_iff htau hrho]
  rw [degradeSandwichedSalvage_def] at hDeg
  exact ⟨by linarith [hDeg.1], by linarith [hDeg.2.2]⟩

section DegradePolicy

variable {K : ℕ} {U L LInv : Fin K → ℝ → ℝ}
  {piPlus piMinus tau rho gamma chi eUnder eOver g : ℝ}

/-- Degradation-adjusted maximal-discharging threshold
$\sigma_{\mathrm{deg}}^+ := \max(f(\gamma / \rho + \chi) - \underline{e}, 0)$. -/
noncomputable def degradeSigmaPlus (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (rho gamma chi eUnder : ℝ) : ℝ :=
  max (aggInvMarginalUtility LInv dBar (gamma / rho + chi) - eUnder) 0

/-- Degradation-adjusted maximal-charging threshold
$\sigma_{\mathrm{deg}}^- := f(\gamma \tau - \chi) + \overline{e}$. -/
def degradeSigmaMinus (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (tau gamma chi eOver : ℝ) : ℝ :=
  aggInvMarginalUtility LInv dBar (gamma * tau - chi) + eOver

/-- Degradation-adjusted partial-discharging-to-idle threshold
$\sigma_{\mathrm{deg}}^{+o} := f(\gamma / \rho + \chi)$. -/
noncomputable def degradeSigmaPlusO (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (rho gamma chi : ℝ) : ℝ :=
  aggInvMarginalUtility LInv dBar (gamma / rho + chi)

/-- Degradation-adjusted idle-to-partial-charging threshold
$\sigma_{\mathrm{deg}}^{-o} := f(\gamma \tau - \chi)$. -/
def degradeSigmaMinusO (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (tau gamma chi : ℝ) : ℝ :=
  aggInvMarginalUtility LInv dBar (gamma * tau - chi)

theorem degradeSigmaPlus_def (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (rho gamma chi eUnder : ℝ) :
    degradeSigmaPlus LInv dBar rho gamma chi eUnder =
      max (aggInvMarginalUtility LInv dBar (gamma / rho + chi) - eUnder) 0 := by rfl

theorem degradeSigmaMinus_def (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (tau gamma chi eOver : ℝ) :
    degradeSigmaMinus LInv dBar tau gamma chi eOver =
      aggInvMarginalUtility LInv dBar (gamma * tau - chi) + eOver := by rfl

theorem degradeSigmaPlusO_def (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ) (rho gamma chi : ℝ) :
    degradeSigmaPlusO LInv dBar rho gamma chi =
      aggInvMarginalUtility LInv dBar (gamma / rho + chi) := by rfl

theorem degradeSigmaMinusO_def (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ) (tau gamma chi : ℝ) :
    degradeSigmaMinusO LInv dBar tau gamma chi =
      aggInvMarginalUtility LInv dBar (gamma * tau - chi) := by rfl

/-- Optimal net consumption schedule $z_{\mathrm{deg}}^\ast(g)$ under storage degradation, with
outer thresholds $\Delta^+$ and $\Delta^-$. -/
noncomputable def degradeOptNetConsumption (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus eUnder eOver g : ℝ) : ℝ :=
  if g < deltaPlus LInv dBar piPlus eUnder then deltaPlus LInv dBar piPlus eUnder - g
  else if g ≤ deltaMinus LInv dBar piMinus eOver then 0
  else deltaMinus LInv dBar piMinus eOver - g

theorem degradeOptNetConsumption_def (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus eUnder eOver g : ℝ) :
    degradeOptNetConsumption LInv dBar piPlus piMinus eUnder eOver g =
      if g < deltaPlus LInv dBar piPlus eUnder then deltaPlus LInv dBar piPlus eUnder - g
      else if g ≤ deltaMinus LInv dBar piMinus eOver then 0
      else deltaMinus LInv dBar piMinus eOver - g := by rfl

/-- Invariance of optimal net consumption to linear storage degradation:
$z_{\mathrm{deg}}^\ast(g) = z^\ast(g)$ for every $g \in \mathbb{R}$. -/
@[simp]
theorem degradeOptNetConsumption_eq_optNetConsumption (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus eUnder eOver g : ℝ) :
    degradeOptNetConsumption LInv dBar piPlus piMinus eUnder eOver g =
      optNetConsumption LInv dBar piPlus piMinus eUnder eOver g := by
  rw [degradeOptNetConsumption_def, optNetConsumption_def]

/-- Optimal degradation-aware storage control schedule $e_{\mathrm{deg}}^\ast(g)$ across the five
storage regimes determined by $\sigma_{\mathrm{deg}}^+ \le \sigma_{\mathrm{deg}}^{+o} \le
\sigma_{\mathrm{deg}}^{-o} \le \sigma_{\mathrm{deg}}^-$. -/
noncomputable def degradeOptStorageControl (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (tau rho gamma chi eUnder eOver g : ℝ) : ℝ :=
  if g < degradeSigmaPlus LInv dBar rho gamma chi eUnder then -eUnder
  else if g ≤ degradeSigmaPlusO LInv dBar rho gamma chi then
    g - degradeSigmaPlusO LInv dBar rho gamma chi
  else if g ≤ degradeSigmaMinusO LInv dBar tau gamma chi then 0
  else if g ≤ degradeSigmaMinus LInv dBar tau gamma chi eOver then
    g - degradeSigmaMinusO LInv dBar tau gamma chi
  else eOver

theorem degradeOptStorageControl_def (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (tau rho gamma chi eUnder eOver g : ℝ) :
    degradeOptStorageControl LInv dBar tau rho gamma chi eUnder eOver g =
      if g < degradeSigmaPlus LInv dBar rho gamma chi eUnder then -eUnder
      else if g ≤ degradeSigmaPlusO LInv dBar rho gamma chi then
        g - degradeSigmaPlusO LInv dBar rho gamma chi
      else if g ≤ degradeSigmaMinusO LInv dBar tau gamma chi then 0
      else if g ≤ degradeSigmaMinus LInv dBar tau gamma chi eOver then
        g - degradeSigmaMinusO LInv dBar tau gamma chi
      else eOver := by rfl

/-- Optimal degradation-aware total consumption schedule
$d_{\mathrm{deg}}^\ast(g) := z_{\mathrm{deg}}^\ast(g) - e_{\mathrm{deg}}^\ast(g) + g$. -/
noncomputable def degradeOptTotalConsumption (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus tau rho gamma chi eUnder eOver g : ℝ) : ℝ :=
  degradeOptNetConsumption LInv dBar piPlus piMinus eUnder eOver g -
    degradeOptStorageControl LInv dBar tau rho gamma chi eUnder eOver g + g

theorem degradeOptTotalConsumption_def (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus tau rho gamma chi eUnder eOver g : ℝ) :
    degradeOptTotalConsumption LInv dBar piPlus piMinus tau rho gamma chi eUnder eOver g =
      degradeOptNetConsumption LInv dBar piPlus piMinus eUnder eOver g -
        degradeOptStorageControl LInv dBar tau rho gamma chi eUnder eOver g + g := by rfl

/-- Optimal degradation-aware individual device consumption schedule $d_{k,\mathrm{deg}}^\ast(g)$
across all seven renewable generation zones with effective rates $\gamma / \rho + \chi$ and
$\gamma \tau - \chi$. -/
noncomputable def degradeOptDeviceConsumption (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus tau rho gamma chi eUnder eOver g : ℝ) (k : Fin K) : ℝ :=
  if g < deltaPlus LInv dBar piPlus eUnder then invMarginalUtility LInv dBar k piPlus
  else if g < degradeSigmaPlus LInv dBar rho gamma chi eUnder then
    invMarginalUtility LInv dBar k (aggInvMarginalUtilityInv LInv dBar (g + eUnder))
  else if g ≤ degradeSigmaPlusO LInv dBar rho gamma chi then
    invMarginalUtility LInv dBar k (gamma / rho + chi)
  else if g ≤ degradeSigmaMinusO LInv dBar tau gamma chi then
    invMarginalUtility LInv dBar k (aggInvMarginalUtilityInv LInv dBar g)
  else if g ≤ degradeSigmaMinus LInv dBar tau gamma chi eOver then
    invMarginalUtility LInv dBar k (gamma * tau - chi)
  else if g ≤ deltaMinus LInv dBar piMinus eOver then
    invMarginalUtility LInv dBar k (aggInvMarginalUtilityInv LInv dBar (g - eOver))
  else invMarginalUtility LInv dBar k piMinus

theorem degradeOptDeviceConsumption_def (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus tau rho gamma chi eUnder eOver g : ℝ) (k : Fin K) :
    degradeOptDeviceConsumption LInv dBar piPlus piMinus tau rho gamma chi eUnder eOver g k =
      if g < deltaPlus LInv dBar piPlus eUnder then invMarginalUtility LInv dBar k piPlus
      else if g < degradeSigmaPlus LInv dBar rho gamma chi eUnder then
        invMarginalUtility LInv dBar k (aggInvMarginalUtilityInv LInv dBar (g + eUnder))
      else if g ≤ degradeSigmaPlusO LInv dBar rho gamma chi then
        invMarginalUtility LInv dBar k (gamma / rho + chi)
      else if g ≤ degradeSigmaMinusO LInv dBar tau gamma chi then
        invMarginalUtility LInv dBar k (aggInvMarginalUtilityInv LInv dBar g)
      else if g ≤ degradeSigmaMinus LInv dBar tau gamma chi eOver then
        invMarginalUtility LInv dBar k (gamma * tau - chi)
      else if g ≤ deltaMinus LInv dBar piMinus eOver then
        invMarginalUtility LInv dBar k (aggInvMarginalUtilityInv LInv dBar (g - eOver))
      else invMarginalUtility LInv dBar k piMinus := by rfl

private lemma stageDegradeObjective_eq_stageCooptObjective_eff (U : Fin K → ℝ → ℝ)
    (piPlus piMinus tau rho gamma chi : ℝ) (d : Fin K → ℝ) (e g : ℝ) :
    stageDegradeObjective U piPlus piMinus tau rho gamma chi d e g =
      stageCooptObjective U piPlus piMinus (gamma * tau - chi) (gamma / rho + chi)⁻¹ 1 d e g := by
  rw [stageDegradeObjective_eq_effective_rates, stageCooptObjective_def, socDelta_def,
    div_inv_eq_mul]; ring

private lemma degrade_thresholds_eq_eff (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (tau rho gamma chi eUnder eOver : ℝ) :
    degradeSigmaPlus LInv dBar rho gamma chi eUnder =
      sigmaPlus LInv dBar 1 (gamma / rho + chi)⁻¹ eUnder ∧
    degradeSigmaPlusO LInv dBar rho gamma chi = sigmaPlusO LInv dBar 1 (gamma / rho + chi)⁻¹ ∧
    degradeSigmaMinusO LInv dBar tau gamma chi = sigmaMinusO LInv dBar 1 (gamma * tau - chi) ∧
    degradeSigmaMinus LInv dBar tau gamma chi eOver =
      sigmaMinus LInv dBar 1 (gamma * tau - chi) eOver := by
  simp [degradeSigmaPlus_def, sigmaPlus_def, degradeSigmaPlusO_def, sigmaPlusO_def,
    degradeSigmaMinusO_def, sigmaMinusO_def, degradeSigmaMinus_def, sigmaMinus_def]

private lemma degradeOptStorageControl_eq_eff (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (tau rho gamma chi eUnder eOver g : ℝ) :
    degradeOptStorageControl LInv dBar tau rho gamma chi eUnder eOver g =
      optStorageControl LInv dBar (gamma * tau - chi) (gamma / rho + chi)⁻¹ 1 eUnder eOver g := by
  obtain ⟨h1, h2, h3, h4⟩ := degrade_thresholds_eq_eff LInv dBar tau rho gamma chi eUnder eOver
  rw [degradeOptStorageControl_def, optStorageControl_def, h1, h2, h3, h4]

private lemma degradeOptDeviceConsumption_eq_eff (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus tau rho gamma chi eUnder eOver g : ℝ) :
    degradeOptDeviceConsumption LInv dBar piPlus piMinus tau rho gamma chi eUnder eOver g =
      optDeviceConsumption LInv dBar piPlus piMinus (gamma * tau - chi) (gamma / rho + chi)⁻¹ 1
        eUnder eOver g := by
  ext k
  obtain ⟨h1, h2, h3, h4⟩ := degrade_thresholds_eq_eff LInv dBar tau rho gamma chi eUnder eOver
  rw [degradeOptDeviceConsumption_def, optDeviceConsumption_def, h1, h2, h3, h4]
  simp only [one_div, inv_inv, mul_one]

/-- Under `DegradeSandwichedSalvage` and $\underline{e}, \overline{e} \ge 0$, the six
degradation-adjusted thresholds satisfy
$\Delta^+ \le \sigma_{\mathrm{deg}}^+ \le \sigma_{\mathrm{deg}}^{+o} \le
\sigma_{\mathrm{deg}}^{-o} \le \sigma_{\mathrm{deg}}^- \le \Delta^-$. -/
theorem thm_Degrade_threshold_order (dBar : Fin K → ℝ) (hAnti : ∀ k, Antitone (LInv k))
    (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver)
    (hSalvage : DegradeSandwichedSalvage piPlus piMinus tau rho gamma chi) :
    deltaPlus LInv dBar piPlus eUnder ≤ degradeSigmaPlus LInv dBar rho gamma chi eUnder ∧
      degradeSigmaPlus LInv dBar rho gamma chi eUnder ≤
        degradeSigmaPlusO LInv dBar rho gamma chi ∧
      degradeSigmaPlusO LInv dBar rho gamma chi ≤ degradeSigmaMinusO LInv dBar tau gamma chi ∧
      degradeSigmaMinusO LInv dBar tau gamma chi ≤
        degradeSigmaMinus LInv dBar tau gamma chi eOver ∧
      degradeSigmaMinus LInv dBar tau gamma chi eOver ≤ deltaMinus LInv dBar piMinus eOver := by
  obtain ⟨h1, h2, h3, h4⟩ := degrade_thresholds_eq_eff LInv dBar tau rho gamma chi eUnder eOver
  rw [h1, h2, h3, h4]; rw [degradeSandwichedSalvage_def] at hSalvage
  exact thm_OptSD_threshold_order dBar hAnti heUnder heOver (by simpa using hSalvage.1)
    (by simpa [one_div, inv_inv] using hSalvage.2.1)
    (by simpa [one_div, inv_inv] using hSalvage.2.2)

/-- Higher battery degradation price $\chi$ lowers $\sigma_{\mathrm{deg}}^{+o}$ (`Antitone`),
shrinking the partial-discharging zone from above. -/
theorem antitone_degradeSigmaPlusO_chi (dBar : Fin K → ℝ) (hAnti : ∀ k, Antitone (LInv k))
    (rho gamma : ℝ) : Antitone (fun chi ↦ degradeSigmaPlusO LInv dBar rho gamma chi) := by
  intro _ _ hchi; simp only [degradeSigmaPlusO_def]
  exact antitone_aggInvMarginalUtility dBar hAnti (by linarith)

/-- Higher battery degradation price $\chi$ raises $\sigma_{\mathrm{deg}}^{-o}$ (`Monotone`),
widening the storage-idle deadband $[\sigma_{\mathrm{deg}}^{+o}, \sigma_{\mathrm{deg}}^{-o}]$. -/
theorem monotone_degradeSigmaMinusO_chi (dBar : Fin K → ℝ) (hAnti : ∀ k, Antitone (LInv k))
    (tau gamma : ℝ) : Monotone (fun chi ↦ degradeSigmaMinusO LInv dBar tau gamma chi) := by
  intro _ _ hchi; simp only [degradeSigmaMinusO_def]
  exact antitone_aggInvMarginalUtility dBar hAnti (by linarith)

/-- For $\overline{d} \succeq 0$, `degradeOptDeviceConsumption` lies in $\mathcal{D}$. -/
theorem degradeOptDeviceConsumption_mem_consumptionSet (LInv : Fin K → ℝ → ℝ)
    {dBar : Fin K → ℝ} (hdBar : ∀ k, 0 ≤ dBar k)
    (piPlus piMinus tau rho gamma chi eUnder eOver g : ℝ) :
    degradeOptDeviceConsumption LInv dBar piPlus piMinus tau rho gamma chi eUnder eOver g ∈
      consumptionSet dBar := by
  rw [degradeOptDeviceConsumption_eq_eff]
  exact optDeviceConsumption_mem_consumptionSet LInv hdBar piPlus piMinus
    (gamma * tau - chi) (gamma / rho + chi)⁻¹ 1 eUnder eOver g

/-- For $\underline{e}, \overline{e} \ge 0$, `degradeOptStorageControl` lies in
$[-\underline{e}, \overline{e}]$. -/
theorem degradeOptStorageControl_mem_Icc (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (tau rho gamma chi : ℝ) (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver) (g : ℝ) :
    degradeOptStorageControl LInv dBar tau rho gamma chi eUnder eOver g ∈
      Set.Icc (-eUnder) eOver := by
  rw [degradeOptStorageControl_eq_eff]
  exact optStorageControl_mem_Icc LInv dBar (gamma * tau - chi) (gamma / rho + chi)⁻¹ 1
    heUnder heOver g

/-- Under `DegradeSandwichedSalvage`, for all $g \ge 0$ the net consumption induced by
`(degradeOptDeviceConsumption, degradeOptStorageControl)` equals `degradeOptNetConsumption`. -/
theorem netConsumption_degradeOptDeviceConsumption (dBar : Fin K → ℝ)
    (hAnti : ∀ k, Antitone (LInv k)) (hCont : ∀ k, Continuous (LInv k))
    (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver)
    (hSalvage : DegradeSandwichedSalvage piPlus piMinus tau rho gamma chi) (hg : 0 ≤ g) :
    netConsumption
        (degradeOptDeviceConsumption LInv dBar piPlus piMinus tau rho gamma chi eUnder eOver g)
        (degradeOptStorageControl LInv dBar tau rho gamma chi eUnder eOver g) g =
      degradeOptNetConsumption LInv dBar piPlus piMinus eUnder eOver g := by
  rw [degradeOptDeviceConsumption_eq_eff, degradeOptStorageControl_eq_eff,
    degradeOptNetConsumption_eq_optNetConsumption]
  rw [degradeSandwichedSalvage_def] at hSalvage
  exact netConsumption_optDeviceConsumption_optStorageControl dBar hAnti hCont heUnder heOver
    (by simpa using hSalvage.1) (by simpa [one_div, inv_inv] using hSalvage.2.1)
    (by simpa [one_div, inv_inv] using hSalvage.2.2) hg

/-- Global single-stage optimality under linear battery degradation: for all $g \ge 0$,
$d \in \mathcal{D}$, and $e \in [-\underline{e}, \overline{e}]$, `(degradeOptDeviceConsumption,
degradeOptStorageControl)` maximizes `stageDegradeObjective` under `DegradeSandwichedSalvage`. -/
theorem thm_Degrade_maximizes_stageDegradeObjective {dBar : Fin K → ℝ}
    (hdBar : ∀ k, 0 ≤ dBar k)
    (hDeriv : ∀ k, ∀ x ∈ Set.Icc 0 (dBar k), HasDerivAt (U k) (L k x) x)
    (hAnti : ∀ k, Antitone (L k)) (hRightInv : ∀ k, Function.RightInverse (LInv k) (L k))
    (hCont : ∀ k, Continuous (LInv k)) (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver)
    (hSalvage : DegradeSandwichedSalvage piPlus piMinus tau rho gamma chi) (hg : 0 ≤ g)
    {d : Fin K → ℝ} (hd : d ∈ consumptionSet dBar) {e : ℝ} (he : e ∈ Set.Icc (-eUnder) eOver) :
    stageDegradeObjective U piPlus piMinus tau rho gamma chi d e g ≤
      stageDegradeObjective U piPlus piMinus tau rho gamma chi
        (degradeOptDeviceConsumption LInv dBar piPlus piMinus tau rho gamma chi eUnder eOver g)
        (degradeOptStorageControl LInv dBar tau rho gamma chi eUnder eOver g) g := by
  rw [stageDegradeObjective_eq_stageCooptObjective_eff,
    stageDegradeObjective_eq_stageCooptObjective_eff,
    degradeOptDeviceConsumption_eq_eff, degradeOptStorageControl_eq_eff]
  rw [degradeSandwichedSalvage_def] at hSalvage
  exact thm_OptSD_maximizes_stageCooptObjective hdBar hDeriv hAnti hRightInv hCont heUnder heOver
    (by simpa using hSalvage.1) (by simpa [one_div, inv_inv] using hSalvage.2.1)
    (by simpa [one_div, inv_inv] using hSalvage.2.2) hg hd he

/-- Strict uniqueness of `(degradeOptDeviceConsumption, degradeOptStorageControl)` as maximizer of
`stageDegradeObjective` over $\mathcal{D} \times [-\underline{e}, \overline{e}]$ for $g \ge 0$
under strictly antitone marginal utilities (`StrictAnti (L k)`) and strict outer salvage bounds
$\pi^- < \gamma \tau - \chi \le \gamma / \rho + \chi < \pi^+$. -/
theorem thm_Degrade_unique_maximizer {dBar : Fin K → ℝ}
    (hdBar : ∀ k, 0 ≤ dBar k)
    (hDeriv : ∀ k, ∀ x ∈ Set.Icc 0 (dBar k), HasDerivAt (U k) (L k x) x)
    (hStrictAnti : ∀ k, StrictAnti (L k)) (hRightInv : ∀ k, Function.RightInverse (LInv k) (L k))
    (hCont : ∀ k, Continuous (LInv k)) (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver)
    (hPiMinus : piMinus < gamma * tau - chi) (hEff : gamma * tau - chi ≤ gamma / rho + chi)
    (hPiPlus : gamma / rho + chi < piPlus) (hg : 0 ≤ g)
    {d : Fin K → ℝ} (hd : d ∈ consumptionSet dBar) {e : ℝ} (he : e ∈ Set.Icc (-eUnder) eOver)
    (hMax : stageDegradeObjective U piPlus piMinus tau rho gamma chi
        (degradeOptDeviceConsumption LInv dBar piPlus piMinus tau rho gamma chi eUnder eOver g)
        (degradeOptStorageControl LInv dBar tau rho gamma chi eUnder eOver g) g ≤
      stageDegradeObjective U piPlus piMinus tau rho gamma chi d e g) :
    d = degradeOptDeviceConsumption LInv dBar piPlus piMinus tau rho gamma chi eUnder eOver g ∧
      e = degradeOptStorageControl LInv dBar tau rho gamma chi eUnder eOver g := by
  rw [stageDegradeObjective_eq_stageCooptObjective_eff,
    stageDegradeObjective_eq_stageCooptObjective_eff,
    degradeOptDeviceConsumption_eq_eff, degradeOptStorageControl_eq_eff] at hMax
  rw [degradeOptDeviceConsumption_eq_eff, degradeOptStorageControl_eq_eff]
  exact thm_OptSD_unique_maximizer hdBar hDeriv hStrictAnti hRightInv hCont heUnder heOver
    (by simpa using hPiMinus) (by simpa [one_div, inv_inv] using hEff)
    (by simpa [one_div, inv_inv] using hPiPlus) hg hd he hMax

end DegradePolicy

/-! ### Multi-Stage Degradation MDP Bellman Value and Policy Optimality -/

/-- Backward-inductive $T$-stage Bellman value function under linear battery storage degradation
cost $C_t(e_t) = \chi ([e_t]^+ + [e_t]^-)$ and non-binding SoC limits. -/
noncomputable def degradeBellmanValue {T K : ℕ} (U : Fin T → Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus : Fin T → ℝ) (tau rho gamma chi eUnder eOver s0 : ℝ)
    (κ : Fin T → Kernel ℝ ℝ) (t : Fin (T + 1)) : ℝ → ℝ → ℝ :=
  Fin.reverseInduction (fun s _ ↦ terminalSalvage gamma s s0)
    (fun i VNext s g ↦ sSup ((fun u : (Fin K → ℝ) × ℝ ↦
      (prosumerSurplus (U i) (piPlus i) (piMinus i) 0 u.1 u.2 g - degradationCost chi u.2) +
        ∫ g', VNext (nextSoC tau rho s u.2) g' ∂(κ i g)) '' nslActionSet dBar eUnder eOver)) t

theorem degradeBellmanValue_def {T K : ℕ} (U : Fin T → Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus : Fin T → ℝ) (tau rho gamma chi eUnder eOver s0 : ℝ)
    (κ : Fin T → Kernel ℝ ℝ) (t : Fin (T + 1)) :
    degradeBellmanValue U dBar piPlus piMinus tau rho gamma chi eUnder eOver s0 κ t =
      Fin.reverseInduction (fun s _ ↦ terminalSalvage gamma s s0)
        (fun i VNext s g ↦ sSup ((fun u : (Fin K → ℝ) × ℝ ↦
          (prosumerSurplus (U i) (piPlus i) (piMinus i) 0 u.1 u.2 g - degradationCost chi u.2) +
            ∫ g', VNext (nextSoC tau rho s u.2) g' ∂(κ i g)) '' nslActionSet dBar eUnder eOver))
        t := by rfl

@[simp]
theorem degradeBellmanValue_last {T K : ℕ} (U : Fin T → Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus : Fin T → ℝ) (tau rho gamma chi eUnder eOver s0 : ℝ)
    (κ : Fin T → Kernel ℝ ℝ) (s g : ℝ) :
    degradeBellmanValue U dBar piPlus piMinus tau rho gamma chi eUnder eOver s0 κ (Fin.last T) s g =
      terminalSalvage gamma s s0 := by simp [degradeBellmanValue]

@[simp]
theorem degradeBellmanValue_castSucc {T K : ℕ} (U : Fin T → Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus : Fin T → ℝ) (tau rho gamma chi eUnder eOver s0 : ℝ)
    (κ : Fin T → Kernel ℝ ℝ) (t : Fin T) (s g : ℝ) :
    degradeBellmanValue U dBar piPlus piMinus tau rho gamma chi eUnder eOver s0 κ t.castSucc s g =
      sSup ((fun u : (Fin K → ℝ) × ℝ ↦
        (prosumerSurplus (U t) (piPlus t) (piMinus t) 0 u.1 u.2 g - degradationCost chi u.2) +
          ∫ g', degradeBellmanValue U dBar piPlus piMinus tau rho gamma chi eUnder eOver s0 κ
            t.succ (nextSoC tau rho s u.2) g' ∂(κ t g)) '' nslActionSet dBar eUnder eOver) := by
  simp [degradeBellmanValue]

/-- Expected cumulative reward-to-go of a Markov policy $\mu$ under linear storage degradation
reward `degradeStageReward`. -/
noncomputable def degradePolicyValue {T K : ℕ} (U : Fin T → Fin K → ℝ → ℝ)
    (piPlus piMinus : Fin T → ℝ) (tau rho gamma chi s0 : ℝ)
    (κ : Fin T → Kernel ℝ ℝ) (μ : Fin T → ℝ → ℝ → (Fin K → ℝ) × ℝ)
    (t : Fin (T + 1)) : ℝ → ℝ → ℝ :=
  Fin.reverseInduction (fun s _ ↦ terminalSalvage gamma s s0)
    (fun i VNext s g ↦
      (prosumerSurplus (U i) (piPlus i) (piMinus i) 0 (μ i s g).1 (μ i s g).2 g -
          degradationCost chi (μ i s g).2) +
        ∫ g', VNext (nextSoC tau rho s (μ i s g).2) g' ∂(κ i g)) t

theorem degradePolicyValue_def {T K : ℕ} (U : Fin T → Fin K → ℝ → ℝ)
    (piPlus piMinus : Fin T → ℝ) (tau rho gamma chi s0 : ℝ)
    (κ : Fin T → Kernel ℝ ℝ) (μ : Fin T → ℝ → ℝ → (Fin K → ℝ) × ℝ) (t : Fin (T + 1)) :
    degradePolicyValue U piPlus piMinus tau rho gamma chi s0 κ μ t =
      Fin.reverseInduction (fun s _ ↦ terminalSalvage gamma s s0)
        (fun i VNext s g ↦
          (prosumerSurplus (U i) (piPlus i) (piMinus i) 0 (μ i s g).1 (μ i s g).2 g -
              degradationCost chi (μ i s g).2) +
            ∫ g', VNext (nextSoC tau rho s (μ i s g).2) g' ∂(κ i g)) t := by rfl

@[simp]
theorem degradePolicyValue_last {T K : ℕ} (U : Fin T → Fin K → ℝ → ℝ)
    (piPlus piMinus : Fin T → ℝ) (tau rho gamma chi s0 : ℝ)
    (κ : Fin T → Kernel ℝ ℝ) (μ : Fin T → ℝ → ℝ → (Fin K → ℝ) × ℝ) (s g : ℝ) :
    degradePolicyValue U piPlus piMinus tau rho gamma chi s0 κ μ (Fin.last T) s g =
      terminalSalvage gamma s s0 := by simp [degradePolicyValue]

@[simp]
theorem degradePolicyValue_castSucc {T K : ℕ} (U : Fin T → Fin K → ℝ → ℝ)
    (piPlus piMinus : Fin T → ℝ) (tau rho gamma chi s0 : ℝ)
    (κ : Fin T → Kernel ℝ ℝ) (μ : Fin T → ℝ → ℝ → (Fin K → ℝ) × ℝ) (t : Fin T) (s g : ℝ) :
    degradePolicyValue U piPlus piMinus tau rho gamma chi s0 κ μ t.castSucc s g =
      (prosumerSurplus (U t) (piPlus t) (piMinus t) 0 (μ t s g).1 (μ t s g).2 g -
          degradationCost chi (μ t s g).2) +
        ∫ g', degradePolicyValue U piPlus piMinus tau rho gamma chi s0 κ μ t.succ
          (nextSoC tau rho s (μ t s g).2) g' ∂(κ t g) := by simp [degradePolicyValue]

/-- Multi-stage degradation-aware closed-form threshold policy. -/
noncomputable def degradeOptPolicy {T K : ℕ} (LInv : Fin T → Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus : Fin T → ℝ) (tau rho gamma chi eUnder eOver : ℝ)
    (t : Fin T) (g : ℝ) : (Fin K → ℝ) × ℝ :=
  (degradeOptDeviceConsumption (LInv t) dBar (piPlus t) (piMinus t) tau rho gamma chi eUnder
      eOver g,
    degradeOptStorageControl (LInv t) dBar tau rho gamma chi eUnder eOver g)

theorem degradeOptPolicy_def {T K : ℕ} (LInv : Fin T → Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus : Fin T → ℝ) (tau rho gamma chi eUnder eOver : ℝ) (t : Fin T) (g : ℝ) :
    degradeOptPolicy LInv dBar piPlus piMinus tau rho gamma chi eUnder eOver t g =
      (degradeOptDeviceConsumption (LInv t) dBar (piPlus t) (piMinus t) tau rho gamma chi eUnder
          eOver g,
        degradeOptStorageControl (LInv t) dBar tau rho gamma chi eUnder eOver g) := by rfl

private lemma sSup_image_add_const_degrade {α : Type*} {S : Set α} (hS : S.Nonempty) {F : α → ℝ}
    (hBdd : BddAbove (F '' S)) (c : ℝ) :
    sSup ((fun u ↦ F u + c) '' S) = sSup (F '' S) + c := by
  rcases hBdd with ⟨M, hM⟩
  have hBdd' : BddAbove ((fun u ↦ F u + c) '' S) := by
    refine ⟨M + c, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    dsimp only; linarith [hM (Set.mem_image_of_mem F hu)]
  refine le_antisymm ?_ ?_
  · refine csSup_le (hS.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    dsimp only; linarith [le_csSup ⟨M, hM⟩ (Set.mem_image_of_mem F hu)]
  · have hle : sSup (F '' S) ≤ sSup ((fun u ↦ F u + c) '' S) - c := by
      refine csSup_le (hS.image F) ?_
      rintro _ ⟨u, hu, rfl⟩
      exact le_sub_iff_add_le.mpr (le_csSup hBdd' (Set.mem_image_of_mem (fun u ↦ F u + c) hu))
    linarith

section DegradeMultiStageMDP

variable {T K : ℕ} {U : Fin T → Fin K → ℝ → ℝ} {dBar : Fin K → ℝ}
  {piPlus piMinus : Fin T → ℝ} {tau rho gamma chi eUnder eOver s0 : ℝ}
  {κ : Fin T → Kernel ℝ ℝ} [∀ t, IsMarkovKernel (κ t)]
  (hMom : HasLinearFirstMoment κ) (hdBar : ∀ k, 0 ≤ dBar k)
  (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver)
  (hU_cont : ∀ t k, ContinuousOn (U t k) (Set.Icc 0 (dBar k)))

include hMom hdBar heUnder heOver hU_cont in
/-- Exact reduction of `degradeBellmanValue` to the effective-rate no-degradation Bellman value
function: $V_t^{\mathrm{deg}}(s, g) = \gamma (s - s_0) + V_t^{\mathrm{eff}}(s_0, g)$ with
effective charging rate $\gamma \tau - \chi$ and discharging rate $\gamma / \rho + \chi$. -/
theorem degradeBellmanValue_eq_terminalSalvage_add_eff (t : Fin (T + 1)) (s g : ℝ) :
    degradeBellmanValue U dBar piPlus piMinus tau rho gamma chi eUnder eOver s0 κ t s g =
      terminalSalvage gamma s s0 +
        bellmanValue U dBar piPlus piMinus (gamma * tau - chi) (gamma / rho + chi)⁻¹ 1
          eUnder eOver s0 κ t s0 g := by
  induction t using Fin.reverseInduction generalizing s g with
  | last => simp [terminalSalvage_def]
  | cast i ih =>
    let tauEff := gamma * tau - chi
    let rhoEff := (gamma / rho + chi)⁻¹
    have hInt := integrable_bellmanValue_succ (piPlus := piPlus) (piMinus := piMinus)
      (tau := tauEff) (rho := rhoEff) (gamma := 1) (s0 := s0) hMom hdBar heUnder heOver hU_cont
      i s0 g
    have himg : (fun u : (Fin K → ℝ) × ℝ ↦
        (prosumerSurplus (U i) (piPlus i) (piMinus i) 0 u.1 u.2 g - degradationCost chi u.2) +
          ∫ g', degradeBellmanValue U dBar piPlus piMinus tau rho gamma chi eUnder eOver s0 κ
            i.succ (nextSoC tau rho s u.2) g' ∂(κ i g)) =
        fun u ↦ stageCooptObjective (U i) (piPlus i) (piMinus i) tauEff rhoEff 1 u.1 u.2 g +
          (terminalSalvage gamma s s0 +
            ∫ g', bellmanValue U dBar piPlus piMinus tauEff rhoEff 1 eUnder eOver s0 κ
              i.succ s0 g' ∂(κ i g)) := by
      ext u
      have hfun : (fun g' ↦ degradeBellmanValue U dBar piPlus piMinus tau rho gamma chi eUnder eOver
            s0 κ i.succ (nextSoC tau rho s u.2) g') =
          fun g' ↦ terminalSalvage gamma (nextSoC tau rho s u.2) s0 +
            bellmanValue U dBar piPlus piMinus tauEff rhoEff 1 eUnder eOver s0 κ i.succ s0 g' :=
        funext (ih (nextSoC tau rho s u.2))
      rw [hfun, integral_add (integrable_const _) hInt, nextSoC_def, terminalSalvage_def,
        terminalSalvage_def, ← stageDegradeObjective_eq_stageCooptObjective_eff,
        stageDegradeObjective_def]
      simp; ring
    rw [degradeBellmanValue_castSucc, himg,
      sSup_image_add_const_degrade (nslActionSet_nonempty hdBar heUnder heOver)
        (bddAbove_stageCooptObjective_nslActionSet (hU_cont i) (piPlus i) (piMinus i)
          tauEff rhoEff 1 eUnder eOver g),
      ← optStageValue_def,
      bellmanValue_castSucc_eq_optStageValue_add_integral hMom hdBar heUnder heOver hU_cont i s0 g]
    ring

include hMom hdBar heUnder heOver hU_cont in
/-- Constant marginal value of storage $\Delta \mapsto V_t^{\mathrm{deg}}(s + \Delta, g) -
V_t^{\mathrm{deg}}(s, g) = \gamma \Delta$ under linear battery storage degradation. -/
theorem degradeBellmanValue_prop_MVoS_shift (t : Fin (T + 1)) (s Δ g : ℝ) :
    degradeBellmanValue U dBar piPlus piMinus tau rho gamma chi eUnder eOver s0 κ t (s + Δ) g =
      degradeBellmanValue U dBar piPlus piMinus tau rho gamma chi eUnder eOver s0 κ t s g +
        gamma * Δ := by
  rw [degradeBellmanValue_eq_terminalSalvage_add_eff hMom hdBar heUnder heOver hU_cont t (s + Δ) g,
    degradeBellmanValue_eq_terminalSalvage_add_eff hMom hdBar heUnder heOver hU_cont t s g,
    terminalSalvage_def, terminalSalvage_def]; ring

include hMom hdBar heUnder heOver hU_cont in
/-- Multi-stage Bellman upper bound under linear battery storage degradation: for every jointly
measurable stagewise-feasible state-dependent policy $\mu$,
$J_t^{\mathrm{deg}, \mu}(s, g) \le V_t^{\mathrm{deg}}(s, g)$. -/
theorem degradePolicyValue_le_degradeBellmanValue_of_measurable
    {μ : Fin T → ℝ → ℝ → (Fin K → ℝ) × ℝ}
    (hFeas : ∀ t s g, μ t s g ∈ nslActionSet dBar eUnder eOver)
    (hMeas : ∀ t, Measurable (Function.uncurry (μ t))) (t : Fin (T + 1)) (s g : ℝ) :
    degradePolicyValue U piPlus piMinus tau rho gamma chi s0 κ μ t s g ≤
      degradeBellmanValue U dBar piPlus piMinus tau rho gamma chi eUnder eOver s0 κ t s g := by
  let tauEff := gamma * tau - chi
  let rhoEff := (gamma / rho + chi)⁻¹
  have hStageLin : ∀ i : Fin T, ∃ C₀ D₀ : ℝ, 0 ≤ C₀ ∧ 0 ≤ D₀ ∧
      ∀ u ∈ nslActionSet dBar eUnder eOver, ∀ g',
        |stageDegradeObjective (U i) (piPlus i) (piMinus i) tau rho gamma chi u.1 u.2 g'| ≤
          C₀ + D₀ * |g'| := fun i ↦ by
    obtain ⟨uMin, _, hMin⟩ := (isCompact_nslActionSet dBar eUnder eOver).exists_isMinOn
      (nslActionSet_nonempty hdBar heUnder heOver)
      (continuousOn_stageCooptObjective (hU_cont i) (piPlus i) (piMinus i) tauEff rhoEff 1
        eUnder eOver 0)
    obtain ⟨uMax, _, hMax⟩ := (isCompact_nslActionSet dBar eUnder eOver).exists_isMaxOn
      (nslActionSet_nonempty hdBar heUnder heOver)
      (continuousOn_stageCooptObjective (hU_cont i) (piPlus i) (piMinus i) tauEff rhoEff 1
        eUnder eOver 0)
    let vMin := stageDegradeObjective (U i) (piPlus i) (piMinus i) tau rho gamma chi uMin.1 uMin.2 0
    let vMax := stageDegradeObjective (U i) (piPlus i) (piMinus i) tau rho gamma chi uMax.1 uMax.2 0
    let M₀ := max |vMin| |vMax|
    refine ⟨M₀, |piPlus i| + |piMinus i|, by positivity, by positivity, fun u hu g' ↦ ?_⟩
    have h0 : |stageDegradeObjective (U i) (piPlus i) (piMinus i) tau rho gamma chi u.1 u.2 0| ≤
        M₀ := by
      have hlo : vMin ≤
          stageDegradeObjective (U i) (piPlus i) (piMinus i) tau rho gamma chi u.1 u.2 0 := by
        dsimp [vMin]
        rw [stageDegradeObjective_eq_stageCooptObjective_eff,
          stageDegradeObjective_eq_stageCooptObjective_eff]
        exact hMin hu
      have hhi : stageDegradeObjective (U i) (piPlus i) (piMinus i) tau rho gamma chi u.1 u.2 0 ≤
          vMax := by
        dsimp [vMax]
        rw [stageDegradeObjective_eq_stageCooptObjective_eff,
          stageDegradeObjective_eq_stageCooptObjective_eff]
        exact hMax hu
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le vMin, le_max_left |vMin| |vMax|],
        le_trans hhi (le_trans (le_abs_self vMax) (le_max_right _ _))⟩
    have heq : stageDegradeObjective (U i) (piPlus i) (piMinus i) tau rho gamma chi u.1 u.2 g' -
        stageDegradeObjective (U i) (piPlus i) (piMinus i) tau rho gamma chi u.1 u.2 0 =
        nemPayment (piPlus i) (piMinus i) 0 (netConsumption u.1 u.2 0) -
          nemPayment (piPlus i) (piMinus i) 0 (netConsumption u.1 u.2 g') := by
      rw [stageDegradeObjective_def, stageDegradeObjective_def, prosumerSurplus_def,
        prosumerSurplus_def]; ring
    have hz : |netConsumption u.1 u.2 0 - netConsumption u.1 u.2 g'| = |g'| := by
      rw [netConsumption_def, netConsumption_def]; ring_nf
    have hdiff : |stageDegradeObjective (U i) (piPlus i) (piMinus i) tau rho gamma chi u.1 u.2 g' -
        stageDegradeObjective (U i) (piPlus i) (piMinus i) tau rho gamma chi u.1 u.2 0| ≤
        (|piPlus i| + |piMinus i|) * |g'| := by
      rw [heq, ← hz]; exact abs_nemPayment_sub_le _ _ _ _
    have htri := abs_add_le
      (stageDegradeObjective (U i) (piPlus i) (piMinus i) tau rho gamma chi u.1 u.2 0)
      (stageDegradeObjective (U i) (piPlus i) (piMinus i) tau rho gamma chi u.1 u.2 g' -
        stageDegradeObjective (U i) (piPlus i) (piMinus i) tau rho gamma chi u.1 u.2 0)
    rw [add_sub_cancel] at htri; linarith
  have hMeasObj : ∀ i : Fin T, StronglyMeasurable (fun sg : ℝ × ℝ ↦
      stageDegradeObjective (U i) (piPlus i) (piMinus i) tau rho gamma chi
        (μ i sg.1 sg.2).1 (μ i sg.1 sg.2).2 sg.2) := fun i ↦ by
    have h_eq : (fun sg : ℝ × ℝ ↦
        stageDegradeObjective (U i) (piPlus i) (piMinus i) tau rho gamma chi
          (μ i sg.1 sg.2).1 (μ i sg.1 sg.2).2 sg.2) =
        fun sg : ℝ × ℝ ↦ (∑ k, U i k ((μ i sg.1 sg.2).1 k)) -
          nemPayment (piPlus i) (piMinus i) 0
            ((∑ k, (μ i sg.1 sg.2).1 k) + (μ i sg.1 sg.2).2 - sg.2) +
          1 * socDelta tauEff rhoEff (μ i sg.1 sg.2).2 := by
      ext sg
      rw [stageDegradeObjective_eq_stageCooptObjective_eff, stageCooptObjective_def,
        prosumerSurplus_def, totalUtility_def, netConsumption_def, totalConsumption_def]
    rw [h_eq]
    have hU_m : Measurable (fun sg : ℝ × ℝ ↦ ∑ k, U i k ((μ i sg.1 sg.2).1 k)) := by
      refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
      let mSub : ℝ × ℝ → Set.Icc 0 (dBar k) := fun sg ↦
        ⟨(μ i sg.1 sg.2).1 k,
          (mem_consumptionSet_iff.mp (mem_nslActionSet_iff.mp (hFeas i sg.1 sg.2)).1) k⟩
      have hSub : Measurable mSub :=
        ((measurable_pi_apply k).comp (hMeas i).fst).subtype_mk
      exact (continuousOn_iff_continuous_domRestrict.mp (hU_cont i k)).measurable.comp hSub
    have hnet_m : Measurable (fun sg : ℝ × ℝ ↦
        (∑ k, (μ i sg.1 sg.2).1 k) + (μ i sg.1 sg.2).2 - sg.2) :=
      ((Finset.measurable_sum Finset.univ fun k _ ↦
        (measurable_pi_apply k).comp (hMeas i).fst).add (hMeas i).snd).sub measurable_snd
    exact ((hU_m.sub ((continuous_nemPayment (piPlus i) (piMinus i) 0).measurable.comp hnet_m)).add
      (measurable_const.mul
        ((continuous_socDelta tauEff rhoEff).measurable.comp (hMeas i).snd))).stronglyMeasurable
  have hDecomp : ∀ r : Fin (T + 1), ∃ w : ℝ × ℝ → ℝ, StronglyMeasurable w ∧
      (∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ s' g', |w (s', g')| ≤ C + D * |g'|) ∧
      (∀ s' g', degradePolicyValue U piPlus piMinus tau rho gamma chi s0 κ μ r s' g' =
        terminalSalvage gamma s' s0 + w (s', g')) ∧
      (∀ s' g', degradePolicyValue U piPlus piMinus tau rho gamma chi s0 κ μ r s' g' ≤
        degradeBellmanValue U dBar piPlus piMinus tau rho gamma chi eUnder eOver s0 κ r s' g') := by
    intro r; induction r using Fin.reverseInduction with
    | last =>
      exact ⟨fun _ ↦ 0, stronglyMeasurable_const, ⟨0, 0, le_rfl, le_rfl, fun _ _ ↦ by simp⟩,
        fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
    | cast i ih =>
      rcases ih with ⟨wNext, hw_meas, ⟨C, D, hC, hD, hw_lin⟩, hw_eq, hw_le⟩
      rcases hasLinearFirstMoment_iff.mp hMom i with ⟨A, B', hA, hB', hMom_i⟩
      rcases hStageLin i with ⟨C₀, D₀, hC₀, hD₀, hStage_lin⟩
      let nextS : ℝ × ℝ → ℝ := fun sg ↦ nextSoC tau rho sg.1 (μ i sg.1 sg.2).2
      have hMeasNextS : Measurable nextS := by
        have hEq : nextS = fun sg ↦ sg.1 + socDelta tau rho (μ i sg.1 sg.2).2 :=
          funext fun sg ↦ nextSoC_def tau rho sg.1 (μ i sg.1 sg.2).2
        rw [hEq]
        exact measurable_fst.add ((continuous_socDelta tau rho).measurable.comp (hMeas i).snd)
      have hw_int_meas : StronglyMeasurable
          (fun sg : ℝ × ℝ ↦ ∫ g'', wNext (nextS sg, g'') ∂(κ i sg.2)) := by
        have hcomp :=
          hw_meas.comp_measurable ((hMeasNextS.comp measurable_fst).prodMk measurable_snd)
        simpa [Kernel.comap_apply] using
          hcomp.integral_kernel_prod_right' (κ := Kernel.comap (κ i) Prod.snd measurable_snd)
      have hw_int (s' g' : ℝ) :
          Integrable (fun g'' ↦ wNext (nextS (s', g'), g'')) (κ i g') ∧
            |∫ g'', wNext (nextS (s', g'), g'') ∂(κ i g')| ≤ (C + D * A) + (D * B') * |g'| :=
        integrable_and_integral_bound_of_linear_growth hMom_i
          (hw_meas.comp_measurable (measurable_const.prodMk measurable_id)) hD
          (hw_lin (nextS (s', g'))) g'
      let w : ℝ × ℝ → ℝ := fun sg ↦
        stageDegradeObjective (U i) (piPlus i) (piMinus i) tau rho gamma chi
            (μ i sg.1 sg.2).1 (μ i sg.1 sg.2).2 sg.2 + ∫ g'', wNext (nextS sg, g'') ∂(κ i sg.2)
      refine ⟨w, (hMeasObj i).add hw_int_meas,
        ⟨C₀ + (C + D * A), D₀ + D * B', by positivity, by positivity, fun s' g' ↦ ?_⟩,
        fun s' g' ↦ ?_, fun s' g' ↦ ?_⟩
      · have htri := abs_add_le
          (stageDegradeObjective (U i) (piPlus i) (piMinus i) tau rho gamma chi
            (μ i s' g').1 (μ i s' g').2 g') (∫ g'', wNext (nextS (s', g'), g'') ∂(κ i g'))
        dsimp [w]; linarith [(hw_int s' g').2, hStage_lin (μ i s' g') (hFeas i s' g') g']
      · have hfun : (fun g'' ↦ degradePolicyValue U piPlus piMinus tau rho gamma chi s0 κ μ i.succ
            (nextSoC tau rho s' (μ i s' g').2) g'') =
            fun g'' ↦ terminalSalvage gamma (nextSoC tau rho s' (μ i s' g').2) s0 +
              wNext (nextS (s', g'), g'') := funext (hw_eq _)
        rw [degradePolicyValue_castSucc, hfun, integral_add (integrable_const _) (hw_int s' g').1,
          nextSoC_def, terminalSalvage_def, terminalSalvage_def]
        dsimp [w]; rw [stageDegradeObjective_def]; simp; ring
      · have hInt_p : Integrable (fun g'' ↦ degradePolicyValue U piPlus piMinus tau rho gamma chi s0
            κ μ i.succ (nextSoC tau rho s' (μ i s' g').2) g'') (κ i g') :=
          (funext (hw_eq _)) ▸ (integrable_const _).add (hw_int s' g').1
        have hInt_eff := integrable_bellmanValue_succ (piPlus := piPlus) (piMinus := piMinus)
          (tau := tauEff) (rho := rhoEff) (gamma := 1) (s0 := s0) hMom hdBar heUnder heOver hU_cont
          i s0 g'
        have hInt_V : Integrable (fun g'' ↦ degradeBellmanValue U dBar piPlus piMinus tau rho gamma
            chi eUnder eOver s0 κ i.succ (nextSoC tau rho s' (μ i s' g').2) g'') (κ i g') :=
          (funext (degradeBellmanValue_eq_terminalSalvage_add_eff hMom hdBar heUnder heOver hU_cont
            i.succ (nextSoC tau rho s' (μ i s' g').2))) ▸ (integrable_const _).add hInt_eff
        have hInt_le := integral_mono hInt_p hInt_V (hw_le _)
        have hV_eq := degradeBellmanValue_eq_terminalSalvage_add_eff (piPlus := piPlus)
          (piMinus := piMinus) (tau := tau) (rho := rho) (gamma := gamma) (chi := chi) (s0 := s0)
          hMom hdBar heUnder heOver hU_cont i.castSucc s' g'
        have hV_next : (fun g'' ↦ degradeBellmanValue U dBar piPlus piMinus tau rho gamma chi eUnder
            eOver s0 κ i.succ (nextSoC tau rho s' (μ i s' g').2) g'') =
            fun g'' ↦ terminalSalvage gamma (nextSoC tau rho s' (μ i s' g').2) s0 +
              bellmanValue U dBar piPlus piMinus tauEff rhoEff 1 eUnder eOver s0 κ i.succ s0 g'' :=
          funext (degradeBellmanValue_eq_terminalSalvage_add_eff hMom hdBar heUnder heOver hU_cont
            i.succ _)
        have hOpt := le_optStageValue (hU_cont i) (piPlus i) (piMinus i) tauEff rhoEff 1 g'
          (hFeas i s' g')
        rw [← stageDegradeObjective_eq_stageCooptObjective_eff] at hOpt
        rw [degradePolicyValue_castSucc, hV_eq,
          bellmanValue_castSucc_eq_optStageValue_add_integral hMom hdBar heUnder heOver hU_cont
            i s0 g', terminalSalvage_def, nextSoC_def]
        rw [hV_next, integral_add (integrable_const _) hInt_eff, nextSoC_def,
          terminalSalvage_def] at hInt_le
        simp only [integral_const, probReal_univ, one_smul] at hInt_le
        rw [stageDegradeObjective_def] at hOpt
        dsimp only [tauEff, rhoEff] at hOpt hInt_le
        linarith
  exact (hDecomp t).choose_spec.2.2.2 s g

end DegradeMultiStageMDP

/-- Multi-stage Bellman attainment under linear battery storage degradation: `degradeOptPolicy`
attains `degradeBellmanValue` for all $g \ge 0$ under `DegradeSandwichedSalvage`. -/
theorem thm_Degrade_policyValue_eq_degradeBellmanValue {T K : ℕ}
    {U L LInv : Fin T → Fin K → ℝ → ℝ} {dBar : Fin K → ℝ}
    {piPlus piMinus : Fin T → ℝ} {tau rho gamma chi eUnder eOver s0 : ℝ}
    {κ : Fin T → Kernel ℝ ℝ} [∀ t, IsMarkovKernel (κ t)]
    (hMom : HasLinearFirstMoment κ) (hNonnegSupp : ∀ t g, (κ t g) (Set.Iio 0) = 0)
    (hdBar : ∀ k, 0 ≤ dBar k) (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver)
    (hDeriv : ∀ t k, ∀ x ∈ Set.Icc 0 (dBar k), HasDerivAt (U t k) (L t k x) x)
    (hAnti : ∀ t k, Antitone (L t k))
    (hRightInv : ∀ t k, Function.RightInverse (LInv t k) (L t k))
    (hCont : ∀ t k, Continuous (LInv t k))
    (hSalvage : ∀ t, DegradeSandwichedSalvage (piPlus t) (piMinus t) tau rho gamma chi)
    (t : Fin (T + 1)) (s : ℝ) {g : ℝ} (hg : 0 ≤ g) :
    degradePolicyValue U piPlus piMinus tau rho gamma chi s0 κ
        (fun i _ g' ↦ degradeOptPolicy LInv dBar piPlus piMinus tau rho gamma chi eUnder eOver i g')
        t s g =
      degradeBellmanValue U dBar piPlus piMinus tau rho gamma chi eUnder eOver s0 κ t s g := by
  have hU_cont : ∀ i k, ContinuousOn (U i k) (Set.Icc 0 (dBar k)) :=
    fun i k x hx ↦ (hDeriv i k x hx).continuousAt.continuousWithinAt
  let tauEff := gamma * tau - chi
  let rhoEff := (gamma / rho + chi)⁻¹
  induction t using Fin.reverseInduction generalizing s g with
  | last => simp
  | cast i ih =>
    rw [degradePolicyValue_castSucc,
      degradeBellmanValue_eq_terminalSalvage_add_eff hMom hdBar heUnder heOver hU_cont
        i.castSucc s g,
      bellmanValue_castSucc_eq_optStageValue_add_integral hMom hdBar heUnder heOver hU_cont i s0 g]
    have hae_nonneg : ∀ᵐ g' ∂(κ i g), 0 ≤ g' := by
      rw [ae_iff]; exact (show {g' : ℝ | ¬ 0 ≤ g'} = Set.Iio 0 by ext g'; simp) ▸ hNonnegSupp i g
    have hae_eq : (fun g' ↦ degradePolicyValue U piPlus piMinus tau rho gamma chi s0 κ
        (fun j _ g'' ↦ degradeOptPolicy LInv dBar piPlus piMinus tau rho gamma chi eUnder eOver j
          g'')
        i.succ
        (nextSoC tau rho s
          (degradeOptPolicy LInv dBar piPlus piMinus tau rho gamma chi eUnder eOver i g).2) g') =ᵐ[
        κ i g]
        fun g' ↦ terminalSalvage gamma
            (nextSoC tau rho s
              (degradeOptPolicy LInv dBar piPlus piMinus tau rho gamma chi eUnder eOver i g).2) s0 +
          bellmanValue U dBar piPlus piMinus tauEff rhoEff 1 eUnder eOver s0 κ i.succ s0 g' := by
      filter_upwards [hae_nonneg] with g' hg'
      rw [ih _ hg']
      exact degradeBellmanValue_eq_terminalSalvage_add_eff hMom hdBar heUnder heOver hU_cont
        i.succ _ g'
    have hInt_V := integrable_bellmanValue_succ (piPlus := piPlus) (piMinus := piMinus)
      (tau := tauEff) (rho := rhoEff) (gamma := 1) (s0 := s0) hMom hdBar heUnder heOver hU_cont
      i s0 g
    have hFeas : degradeOptPolicy LInv dBar piPlus piMinus tau rho gamma chi eUnder eOver i g ∈
        nslActionSet dBar eUnder eOver :=
      mem_nslActionSet_iff.mpr
        ⟨degradeOptDeviceConsumption_mem_consumptionSet (LInv i) hdBar _ _ _ _ _ _ _ _ g,
          degradeOptStorageControl_mem_Icc (LInv i) dBar _ _ _ _ heUnder heOver g⟩
    have hOpt : optStageValue (U i) dBar (piPlus i) (piMinus i) tauEff rhoEff 1 eUnder eOver g =
        stageDegradeObjective (U i) (piPlus i) (piMinus i) tau rho gamma chi
          (degradeOptPolicy LInv dBar piPlus piMinus tau rho gamma chi eUnder eOver i g).1
          (degradeOptPolicy LInv dBar piPlus piMinus tau rho gamma chi eUnder eOver i g).2 g := by
      rw [optStageValue_eq_of_maximizer (hU_cont i) (piPlus i) (piMinus i) tauEff rhoEff 1 g hFeas]
      · exact (stageDegradeObjective_eq_stageCooptObjective_eff _ _ _ _ _ _ _ _ _ _).symm
      · intro u hu
        obtain ⟨hd_u, he_u⟩ := mem_nslActionSet_iff.mp hu
        rw [← stageDegradeObjective_eq_stageCooptObjective_eff,
          ← stageDegradeObjective_eq_stageCooptObjective_eff]
        exact thm_Degrade_maximizes_stageDegradeObjective hdBar (hDeriv i) (hAnti i) (hRightInv i)
          (hCont i) heUnder heOver (hSalvage i) hg hd_u he_u
    rw [integral_congr_ae hae_eq, integral_add (integrable_const _) hInt_V, hOpt,
      nextSoC_def, terminalSalvage_def, terminalSalvage_def, stageDegradeObjective_def]
    simp; ring

/-- Global multi-stage MDP optimality under linear battery storage degradation: `degradeOptPolicy`
maximizes `degradePolicyValue` over all jointly measurable stagewise-feasible state-dependent
policies $\mu$ for $g \ge 0$ under `DegradeSandwichedSalvage`. -/
theorem thm_Degrade_optimal_mdp_policy {T K : ℕ}
    {U L LInv : Fin T → Fin K → ℝ → ℝ} {dBar : Fin K → ℝ}
    {piPlus piMinus : Fin T → ℝ} {tau rho gamma chi eUnder eOver s0 : ℝ}
    {κ : Fin T → Kernel ℝ ℝ} [∀ t, IsMarkovKernel (κ t)]
    (hMom : HasLinearFirstMoment κ) (hNonnegSupp : ∀ t g, (κ t g) (Set.Iio 0) = 0)
    (hdBar : ∀ k, 0 ≤ dBar k) (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver)
    (hDeriv : ∀ t k, ∀ x ∈ Set.Icc 0 (dBar k), HasDerivAt (U t k) (L t k x) x)
    (hAnti : ∀ t k, Antitone (L t k))
    (hRightInv : ∀ t k, Function.RightInverse (LInv t k) (L t k))
    (hCont : ∀ t k, Continuous (LInv t k))
    (hSalvage : ∀ t, DegradeSandwichedSalvage (piPlus t) (piMinus t) tau rho gamma chi)
    {μ : Fin T → ℝ → ℝ → (Fin K → ℝ) × ℝ}
    (hFeas : ∀ i s' g', μ i s' g' ∈ nslActionSet dBar eUnder eOver)
    (hMeas : ∀ i, Measurable (Function.uncurry (μ i)))
    (t : Fin (T + 1)) (s : ℝ) {g : ℝ} (hg : 0 ≤ g) :
    degradePolicyValue U piPlus piMinus tau rho gamma chi s0 κ μ t s g ≤
      degradePolicyValue U piPlus piMinus tau rho gamma chi s0 κ
        (fun i _ g' ↦ degradeOptPolicy LInv dBar piPlus piMinus tau rho gamma chi eUnder eOver i g')
        t s g := by
  have hU_cont : ∀ i k, ContinuousOn (U i k) (Set.Icc 0 (dBar k)) :=
    fun i k x hx ↦ (hDeriv i k x hx).continuousAt.continuousWithinAt
  rw [thm_Degrade_policyValue_eq_degradeBellmanValue hMom hNonnegSupp hdBar heUnder heOver hDeriv
    hAnti hRightInv hCont hSalvage t s hg]
  exact degradePolicyValue_le_degradeBellmanValue_of_measurable hMom hdBar heUnder heOver hU_cont
    hFeas hMeas t s g

/-! ### Appendix E: Reverse Power Flow Reduction and Utility Net Cost Benefits -/

/-- Reverse power flow $[z]^- = \max(0, -z)$ exported at the utility revenue meter when $z < 0$,
and zero when $z \ge 0$. -/
def reversePowerFlow (z : ℝ) : ℝ := negPart z

theorem reversePowerFlow_def (z : ℝ) : reversePowerFlow z = negPart z := by rfl

/-- Reverse power flow is always non-negative. -/
theorem reversePowerFlow_nonneg (z : ℝ) : 0 ≤ reversePowerFlow z := by
  rw [reversePowerFlow_def]; exact negPart_nonneg z

/-- Reverse power flow vanishes whenever net consumption $z \ge 0$. -/
theorem reversePowerFlow_eq_zero_of_nonneg {z : ℝ} (hz : 0 ≤ z) : reversePowerFlow z = 0 := by
  rw [reversePowerFlow_def]; exact negPart_of_nonneg hz

/-- When net consumption $z \le 0$, reverse power flow equals $-z$. -/
theorem reversePowerFlow_of_nonpos {z : ℝ} (hz : z ≤ 0) : reversePowerFlow z = -z := by
  rw [reversePowerFlow_def]; exact negPart_of_nonpos hz

/-- Reverse power flow is antitone in net consumption. -/
theorem antitone_reversePowerFlow : Antitone reversePowerFlow := by
  intro _ _ hz; rw [reversePowerFlow_def, reversePowerFlow_def, negPart_def, negPart_def]
  exact max_le_max le_rfl (neg_le_neg hz)

section CustomerClassComparison

variable {K : ℕ} {LInv : Fin K → ℝ → ℝ} {dBar : Fin K → ℝ}
  {piPlus piMinus tau rho gamma eUnder eOver g : ℝ}

/-- Net consumption $z^{\mathrm{PDG}}(g) = f(\pi^+) - g$ of a Passive DG prosumer ($e = 0$, fixed
consumer schedule $d_k = f_k(\pi^+)$). -/
def passiveDGNetConsumption (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ) (piPlus g : ℝ) : ℝ :=
  netConsumption (fun k ↦ invMarginalUtility LInv dBar k piPlus) 0 g

theorem passiveDGNetConsumption_def (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ) (piPlus g : ℝ) :
    passiveDGNetConsumption LInv dBar piPlus g =
      netConsumption (fun k ↦ invMarginalUtility LInv dBar k piPlus) 0 g := by rfl

/-- Closed-form expression $z^{\mathrm{PDG}}(g) = f(\pi^+) - g$ for Passive DG net consumption. -/
@[simp]
theorem passiveDGNetConsumption_eq (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ) (piPlus g : ℝ) :
    passiveDGNetConsumption LInv dBar piPlus g = aggInvMarginalUtility LInv dBar piPlus - g := by
  rw [passiveDGNetConsumption_def, netConsumption_def, totalConsumption_def,
    ← aggInvMarginalUtility_def, add_zero]

/-- Net consumption $z^{\mathrm{ADG}}(g)$ of an Active DG prosumer ($e = 0$, co-optimized flexible
demand `noStorageOptDeviceConsumption` as a function of $g$). -/
noncomputable def activeDGNetConsumption (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus g : ℝ) : ℝ :=
  netConsumption (noStorageOptDeviceConsumption LInv dBar piPlus piMinus g) 0 g

theorem activeDGNetConsumption_def (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus g : ℝ) :
    activeDGNetConsumption LInv dBar piPlus piMinus g =
      netConsumption (noStorageOptDeviceConsumption LInv dBar piPlus piMinus g) 0 g := by rfl

/-- Net consumption $z^{\mathrm{PSDG}}(g)$ of a Passive SDG prosumer (fixed consumer demand
$\hat{d}_k = f_k(\pi^+)$ paired with optimal storage control `passiveOptStorageControl`). -/
noncomputable def passiveSDGNetConsumption (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus eUnder eOver g : ℝ) : ℝ :=
  netConsumption (fun k ↦ invMarginalUtility LInv dBar k piPlus)
    (passiveOptStorageControl (aggInvMarginalUtility LInv dBar piPlus) eUnder eOver g) g

theorem passiveSDGNetConsumption_def (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus eUnder eOver g : ℝ) :
    passiveSDGNetConsumption LInv dBar piPlus eUnder eOver g =
      netConsumption (fun k ↦ invMarginalUtility LInv dBar k piPlus)
        (passiveOptStorageControl (aggInvMarginalUtility LInv dBar piPlus) eUnder eOver g) g := by
  rfl

/-- Three-zone piecewise-linear formula for `passiveSDGNetConsumption` when
$\underline{e}, \overline{e} \ge 0$. -/
theorem passiveSDGNetConsumption_eq_threeZone (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus : ℝ) (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver) (g : ℝ) :
    passiveSDGNetConsumption LInv dBar piPlus eUnder eOver g =
      if g < aggInvMarginalUtility LInv dBar piPlus - eUnder then
        aggInvMarginalUtility LInv dBar piPlus - eUnder - g
      else if g ≤ aggInvMarginalUtility LInv dBar piPlus + eOver then 0
      else aggInvMarginalUtility LInv dBar piPlus + eOver - g := by
  rw [passiveSDGNetConsumption_def, netConsumption_def, totalConsumption_def,
    ← aggInvMarginalUtility_def,
    passiveOptStorageControl_eq_threeZone (aggInvMarginalUtility LInv dBar piPlus) heUnder heOver g]
  split_ifs <;> linarith

/-- Net-zero zone inclusion for Active DG: when $\underline{e}, \overline{e} \ge 0$, the Active DG
net-zero interval $[f(\pi^+), f(\pi^-)]$ is a subset of $[\Delta^+, \Delta^-]$. -/
theorem activeDG_netZeroZone_subset_activeSDG (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus : ℝ) (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver) :
    Set.Icc (aggInvMarginalUtility LInv dBar piPlus) (aggInvMarginalUtility LInv dBar piMinus) ⊆
      Set.Icc (deltaPlus LInv dBar piPlus eUnder) (deltaMinus LInv dBar piMinus eOver) := by
  intro g hg; rw [Set.mem_Icc, deltaPlus_def, deltaMinus_def]
  have hf_nn := aggInvMarginalUtility_nonneg LInv dBar piPlus
  exact ⟨max_le (by linarith [hg.1]) (by linarith [hg.1]), by linarith [hg.2]⟩

/-- Net-zero zone inclusion for Passive SDG: when $\pi^- \le \pi^+$ and $L_k^{-1}$ are antitone,
the Passive SDG net-zero interval $[\max(f(\pi^+) - \underline{e}, 0), f(\pi^+) + \overline{e}]$
is a subset of $[\Delta^+, \Delta^-]$. -/
theorem passiveSDG_netZeroZone_subset_activeSDG (dBar : Fin K → ℝ)
    (hAnti : ∀ k, Antitone (LInv k)) (hPi : piMinus ≤ piPlus) (eUnder eOver : ℝ) :
    Set.Icc (max (aggInvMarginalUtility LInv dBar piPlus - eUnder) 0)
        (aggInvMarginalUtility LInv dBar piPlus + eOver) ⊆
      Set.Icc (deltaPlus LInv dBar piPlus eUnder) (deltaMinus LInv dBar piMinus eOver) := by
  intro g hg; rw [Set.mem_Icc, deltaPlus_def, deltaMinus_def]
  have hf := antitone_aggInvMarginalUtility dBar hAnti hPi
  exact ⟨hg.1, by linarith [hg.2]⟩

/-- Active DG achieves zero net consumption at every $g \in [f(\pi^+), f(\pi^-)]$. -/
theorem activeDG_netZero_on_zone (dBar : Fin K → ℝ) (hCont : ∀ k, Continuous (LInv k))
    (hPi : piMinus ≤ piPlus)
    (hg : g ∈ Set.Icc (aggInvMarginalUtility LInv dBar piPlus)
      (aggInvMarginalUtility LInv dBar piMinus)) :
    activeDGNetConsumption LInv dBar piPlus piMinus g = 0 := by
  rw [activeDGNetConsumption_def, thm_OptD_netConsumption dBar hCont hPi g]
  simp [not_lt.mpr hg.1, hg.2]

/-- Passive SDG achieves zero net consumption at every
$g \in [\max(f(\pi^+) - \underline{e}, 0), f(\pi^+) + \overline{e}]$. -/
theorem passiveSDG_netZero_on_zone (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ) (piPlus : ℝ)
    (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver)
    (hg : g ∈ Set.Icc (max (aggInvMarginalUtility LInv dBar piPlus - eUnder) 0)
      (aggInvMarginalUtility LInv dBar piPlus + eOver)) :
    passiveSDGNetConsumption LInv dBar piPlus eUnder eOver g = 0 := by
  rw [passiveSDGNetConsumption_eq_threeZone LInv dBar piPlus heUnder heOver g]
  simp [not_lt.mpr (le_trans (le_max_left _ _) hg.1), hg.2]

/-- Active SDG achieves zero net consumption at every $g \in [\Delta^+, \Delta^-]$. -/
theorem activeSDG_netZero_on_zone (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus eUnder eOver : ℝ)
    {g : ℝ} (hg : g ∈ Set.Icc (deltaPlus LInv dBar piPlus eUnder)
      (deltaMinus LInv dBar piMinus eOver)) :
    optNetConsumption LInv dBar piPlus piMinus eUnder eOver g = 0 := by
  rw [optNetConsumption_def]; simp [not_lt.mpr hg.1, hg.2]

private lemma rpf_passiveDG_eq (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ) (piPlus g : ℝ) :
    reversePowerFlow (passiveDGNetConsumption LInv dBar piPlus g) =
      max 0 (g - aggInvMarginalUtility LInv dBar piPlus) := by
  rw [reversePowerFlow_def, negPart_def, passiveDGNetConsumption_eq, neg_sub]

private lemma rpf_activeDG_eq (dBar : Fin K → ℝ)
    (hAnti : ∀ k, Antitone (LInv k)) (hCont : ∀ k, Continuous (LInv k))
    (hPi : piMinus ≤ piPlus) (g : ℝ) :
    reversePowerFlow (activeDGNetConsumption LInv dBar piPlus piMinus g) =
      max 0 (g - aggInvMarginalUtility LInv dBar piMinus) := by
  have hf := antitone_aggInvMarginalUtility dBar hAnti hPi
  rw [reversePowerFlow_def, negPart_def, activeDGNetConsumption_def,
    thm_OptD_netConsumption dBar hCont hPi g]
  simp only [max_def]; split_ifs <;> linarith

private lemma rpf_passiveSDG_eq (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ) (piPlus : ℝ)
    (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver) (g : ℝ) :
    reversePowerFlow (passiveSDGNetConsumption LInv dBar piPlus eUnder eOver g) =
      max 0 (g - (aggInvMarginalUtility LInv dBar piPlus + eOver)) := by
  rw [reversePowerFlow_def, negPart_def,
    passiveSDGNetConsumption_eq_threeZone LInv dBar piPlus heUnder heOver g]
  simp only [max_def]; split_ifs <;> linarith

private lemma rpf_activeSDG_eq (dBar : Fin K → ℝ) (hAnti : ∀ k, Antitone (LInv k))
    (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver) (hPi : piMinus ≤ piPlus) (g : ℝ) :
    reversePowerFlow (optNetConsumption LInv dBar piPlus piMinus eUnder eOver g) =
      max 0 (g - (aggInvMarginalUtility LInv dBar piMinus + eOver)) := by
  have hf := antitone_aggInvMarginalUtility dBar hAnti hPi
  have hf_nn := aggInvMarginalUtility_nonneg LInv dBar piPlus
  have hdp_le : deltaPlus LInv dBar piPlus eUnder ≤
      aggInvMarginalUtility LInv dBar piMinus + eOver := by
    rw [deltaPlus_def]; exact max_le (by linarith) (by linarith)
  rw [reversePowerFlow_def, negPart_def, optNetConsumption_def, deltaMinus_def]
  simp only [max_def]; split_ifs <;> linarith

/-- Pointwise reverse power flow (RPF) dominance hierarchy across all four prosumer DER classes:
under $\pi^- \le \tau \gamma \le \gamma / \rho \le \pi^+$, $\underline{e}, \overline{e} \ge 0$, and
$g \ge 0$, Active SDG achieves the smallest RPF, dominating both Active DG and Passive SDG, each of
which dominates Passive DG. -/
theorem rpf_reduction_pointwise (dBar : Fin K → ℝ)
    (hAnti : ∀ k, Antitone (LInv k)) (hCont : ∀ k, Continuous (LInv k))
    (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver)
    (hPiMinus : piMinus ≤ tau * gamma) (hEff : tau * gamma ≤ gamma / rho)
    (hPiPlus : gamma / rho ≤ piPlus) (hg : 0 ≤ g) :
    let zASDG := netConsumption
      (optDeviceConsumption LInv dBar piPlus piMinus tau rho gamma eUnder eOver g)
      (optStorageControl LInv dBar tau rho gamma eUnder eOver g) g
    zASDG = optNetConsumption LInv dBar piPlus piMinus eUnder eOver g ∧
      reversePowerFlow zASDG ≤
        reversePowerFlow (activeDGNetConsumption LInv dBar piPlus piMinus g) ∧
      reversePowerFlow zASDG ≤
        reversePowerFlow (passiveSDGNetConsumption LInv dBar piPlus eUnder eOver g) ∧
      reversePowerFlow (activeDGNetConsumption LInv dBar piPlus piMinus g) ≤
        reversePowerFlow (passiveDGNetConsumption LInv dBar piPlus g) ∧
      reversePowerFlow (passiveSDGNetConsumption LInv dBar piPlus eUnder eOver g) ≤
        reversePowerFlow (passiveDGNetConsumption LInv dBar piPlus g) := by
  intro zASDG
  have hPi : piMinus ≤ piPlus := le_trans hPiMinus (le_trans hEff hPiPlus)
  have hf := antitone_aggInvMarginalUtility dBar hAnti hPi
  have hz_eq : zASDG = optNetConsumption LInv dBar piPlus piMinus eUnder eOver g :=
    netConsumption_optDeviceConsumption_optStorageControl dBar hAnti hCont heUnder heOver
      hPiMinus hEff hPiPlus hg
  refine ⟨hz_eq, ?_, ?_, ?_, ?_⟩
  · rw [hz_eq, rpf_activeSDG_eq dBar hAnti heUnder heOver hPi g,
      rpf_activeDG_eq dBar hAnti hCont hPi g]
    exact max_le_max le_rfl (by linarith)
  · rw [hz_eq, rpf_activeSDG_eq dBar hAnti heUnder heOver hPi g,
      rpf_passiveSDG_eq LInv dBar piPlus heUnder heOver g]
    exact max_le_max le_rfl (by linarith)
  · rw [rpf_activeDG_eq dBar hAnti hCont hPi g, rpf_passiveDG_eq]
    exact max_le_max le_rfl (by linarith)
  · rw [rpf_passiveSDG_eq LInv dBar piPlus heUnder heOver g, rpf_passiveDG_eq]
    exact max_le_max le_rfl (by linarith)

/-- Lowering the export rate $\pi^-$ reduces (is monotone non-decreasing in $\pi^-$) the reverse
power flow of an Active DG prosumer on $(-\infty, \pi^+]$. -/
theorem monotone_rpf_activeDG_piMinus (dBar : Fin K → ℝ)
    (hAnti : ∀ k, Antitone (LInv k)) (hCont : ∀ k, Continuous (LInv k)) (piPlus g : ℝ) :
    MonotoneOn (fun piMinus ↦ reversePowerFlow (activeDGNetConsumption LInv dBar piPlus piMinus g))
      (Set.Iic piPlus) := by
  intro p₁ hp₁ p₂ hp₂ hp; dsimp only
  rw [rpf_activeDG_eq dBar hAnti hCont hp₁ g, rpf_activeDG_eq dBar hAnti hCont hp₂ g]
  exact max_le_max le_rfl (by linarith [antitone_aggInvMarginalUtility dBar hAnti hp])

/-- Lowering the export rate $\pi^-$ reduces (is monotone non-decreasing in $\pi^-$) the reverse
power flow of an Active SDG prosumer on $(-\infty, \pi^+]$. -/
theorem monotone_rpf_activeSDG_piMinus (dBar : Fin K → ℝ)
    (hAnti : ∀ k, Antitone (LInv k)) (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver) (piPlus g : ℝ) :
    MonotoneOn (fun piMinus ↦
      reversePowerFlow (optNetConsumption LInv dBar piPlus piMinus eUnder eOver g))
      (Set.Iic piPlus) := by
  intro p₁ hp₁ p₂ hp₂ hp; dsimp only
  rw [rpf_activeSDG_eq dBar hAnti heUnder heOver hp₁ g,
    rpf_activeSDG_eq dBar hAnti heUnder heOver hp₂ g]
  exact max_le_max le_rfl (by linarith [antitone_aggInvMarginalUtility dBar hAnti hp])

/-! ### Customer Bill Savings and Utility Avoided-Cost / Net-Cost Analysis -/

/-- Customer electricity bill savings
$\Delta P_\pi^{\mathrm{NEM}}(z) := P_\pi^{\mathrm{NEM}}(f(\pi^+)) - P_\pi^{\mathrm{NEM}}(z)$
due to behind-the-meter DER relative to a non-adopting baseline consumer with demand $f(\pi^+)$. -/
def billSavings (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ) (piPlus piMinus z : ℝ) : ℝ :=
  nemPayment piPlus piMinus 0 (aggInvMarginalUtility LInv dBar piPlus) -
    nemPayment piPlus piMinus 0 z

theorem billSavings_def (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ) (piPlus piMinus z : ℝ) :
    billSavings LInv dBar piPlus piMinus z =
      nemPayment piPlus piMinus 0 (aggInvMarginalUtility LInv dBar piPlus) -
        nemPayment piPlus piMinus 0 z := by rfl

/-- Any fixed monthly charge $\pi^0$ cancels out of `billSavings`. -/
theorem billSavings_eq_nemPayment_sub (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus piZero z : ℝ) :
    nemPayment piPlus piMinus piZero (aggInvMarginalUtility LInv dBar piPlus) -
        nemPayment piPlus piMinus piZero z =
      billSavings LInv dBar piPlus piMinus z := by
  rw [billSavings_def, nemPayment_def, nemPayment_def, nemPayment_def, nemPayment_def]; ring

/-- Utility net cost $\Psi := \Delta P_\pi^{\mathrm{NEM}}(z) - \pi^{\mathrm{AC}} g$, equal to
customer bill savings minus the avoided-cost benefit $\pi^{\mathrm{AC}} g$ of renewable generation
$g$ at avoided-cost rate $\pi^{\mathrm{AC}}$. -/
def utilityNetCost (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus piAC z g : ℝ) : ℝ :=
  billSavings LInv dBar piPlus piMinus z - piAC * g

theorem utilityNetCost_def (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus piAC z g : ℝ) :
    utilityNetCost LInv dBar piPlus piMinus piAC z g =
      billSavings LInv dBar piPlus piMinus z - piAC * g := by rfl

private lemma monotone_nemPayment {piPlus piMinus : ℝ}
    (hPlus : 0 ≤ piPlus) (hMinus : 0 ≤ piMinus) (piZero : ℝ) :
    Monotone (nemPayment piPlus piMinus piZero) := by
  intro z₁ z₂ hz; rw [nemPayment_def, nemPayment_def]
  have hp : posPart z₁ ≤ posPart z₂ := by rw [posPart_def, posPart_def]; exact max_le_max le_rfl hz
  have hn : negPart z₂ ≤ negPart z₁ := by
    rw [negPart_def, negPart_def]; exact max_le_max le_rfl (neg_le_neg hz)
  linarith [mul_le_mul_of_nonneg_left hp hPlus, mul_le_mul_of_nonneg_left hn hMinus]

private lemma antitone_utilityNetCost_z (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    {piPlus piMinus : ℝ} (hPlus : 0 ≤ piPlus) (hMinus : 0 ≤ piMinus) (piAC g : ℝ) :
    Antitone (fun z ↦ utilityNetCost LInv dBar piPlus piMinus piAC z g) := by
  intro z₁ z₂ hz; dsimp only
  rw [utilityNetCost_def, utilityNetCost_def, billSavings_def, billSavings_def]
  linarith [monotone_nemPayment hPlus hMinus 0 hz]

/-- Active DG incurs smaller or equal utility net cost than Passive DG at every renewable
generation level $g \in \mathbb{R}$ whenever $0 \le \pi^- \le \pi^+$. -/
theorem utilityNetCost_activeDG_le_passiveDG (dBar : Fin K → ℝ)
    (hAnti : ∀ k, Antitone (LInv k)) (hCont : ∀ k, Continuous (LInv k))
    (hMinus : 0 ≤ piMinus) (hPi : piMinus ≤ piPlus) (piAC g : ℝ) :
    utilityNetCost LInv dBar piPlus piMinus piAC
        (activeDGNetConsumption LInv dBar piPlus piMinus g) g ≤
      utilityNetCost LInv dBar piPlus piMinus piAC
        (passiveDGNetConsumption LInv dBar piPlus g) g := by
  refine antitone_utilityNetCost_z LInv dBar (le_trans hMinus hPi) hMinus piAC g ?_
  have hf := antitone_aggInvMarginalUtility dBar hAnti hPi
  rw [passiveDGNetConsumption_eq, activeDGNetConsumption_def,
    thm_OptD_netConsumption dBar hCont hPi g]
  split_ifs <;> linarith

/-- During PV generation hours in the Active SDG net-zero slice $g \in [f(\pi^+), \Delta^-]$,
Active SDG incurs smaller or equal utility net cost than Passive DG, with exact difference
$\Psi^{\mathrm{PDG}}(g) - \Psi^{\mathrm{ASDG}}(g) = \pi^- (g - f(\pi^+)) \ge 0$. -/
theorem utilityNetCost_activeSDG_le_on_netZeroZone (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    {piPlus piMinus eUnder eOver piAC g : ℝ}
    (hMinus : 0 ≤ piMinus) (heUnder : 0 ≤ eUnder)
    (hg : g ∈ Set.Icc (aggInvMarginalUtility LInv dBar piPlus)
      (deltaMinus LInv dBar piMinus eOver)) :
    utilityNetCost LInv dBar piPlus piMinus piAC
        (passiveDGNetConsumption LInv dBar piPlus g) g -
      utilityNetCost LInv dBar piPlus piMinus piAC
        (optNetConsumption LInv dBar piPlus piMinus eUnder eOver g) g =
        piMinus * (g - aggInvMarginalUtility LInv dBar piPlus) ∧
      utilityNetCost LInv dBar piPlus piMinus piAC
        (optNetConsumption LInv dBar piPlus piMinus eUnder eOver g) g ≤
      utilityNetCost LInv dBar piPlus piMinus piAC
        (passiveDGNetConsumption LInv dBar piPlus g) g := by
  have hdp_le : deltaPlus LInv dBar piPlus eUnder ≤ g := by
    rw [deltaPlus_def]
    exact max_le (by linarith [hg.1])
      (le_trans (aggInvMarginalUtility_nonneg LInv dBar piPlus) hg.1)
  have hz_asdg := activeSDG_netZero_on_zone LInv dBar piPlus piMinus eUnder eOver ⟨hdp_le, hg.2⟩
  have hz_pdg_np : passiveDGNetConsumption LInv dBar piPlus g ≤ 0 := by
    rw [passiveDGNetConsumption_eq]; linarith [hg.1]
  have hdiff : utilityNetCost LInv dBar piPlus piMinus piAC
        (passiveDGNetConsumption LInv dBar piPlus g) g -
      utilityNetCost LInv dBar piPlus piMinus piAC
        (optNetConsumption LInv dBar piPlus piMinus eUnder eOver g) g =
      piMinus * (g - aggInvMarginalUtility LInv dBar piPlus) := by
    rw [hz_asdg, utilityNetCost_def, utilityNetCost_def, billSavings_def, billSavings_def,
      nemPayment_zero, nemPayment_of_nonpos piPlus piMinus 0 hz_pdg_np,
      passiveDGNetConsumption_eq]
    ring
  exact ⟨hdiff, by linarith [mul_nonneg hMinus (sub_nonneg.mpr hg.1)]⟩

/-- Full PV-hour utility net cost dominance for all $g \ge f(\pi^+)$: Active SDG incurs smaller or
equal utility net cost than both Active DG and Passive SDG, each of which incurs smaller or equal
utility net cost than Passive DG. -/
theorem utilityNetCost_activeSDG_le_of_pv_surplus (dBar : Fin K → ℝ)
    (hAnti : ∀ k, Antitone (LInv k)) (hCont : ∀ k, Continuous (LInv k))
    (hMinus : 0 ≤ piMinus) (hPi : piMinus ≤ piPlus)
    (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver) (piAC : ℝ)
    {g : ℝ} (hg : aggInvMarginalUtility LInv dBar piPlus ≤ g) :
    let psi := fun z ↦ utilityNetCost LInv dBar piPlus piMinus piAC z g
    psi (optNetConsumption LInv dBar piPlus piMinus eUnder eOver g) ≤
        psi (activeDGNetConsumption LInv dBar piPlus piMinus g) ∧
      psi (optNetConsumption LInv dBar piPlus piMinus eUnder eOver g) ≤
        psi (passiveSDGNetConsumption LInv dBar piPlus eUnder eOver g) ∧
      psi (activeDGNetConsumption LInv dBar piPlus piMinus g) ≤
        psi (passiveDGNetConsumption LInv dBar piPlus g) ∧
      psi (passiveSDGNetConsumption LInv dBar piPlus eUnder eOver g) ≤
        psi (passiveDGNetConsumption LInv dBar piPlus g) := by
  intro psi
  have hPlus : 0 ≤ piPlus := le_trans hMinus hPi
  have hf := antitone_aggInvMarginalUtility dBar hAnti hPi
  have hdp_le : deltaPlus LInv dBar piPlus eUnder ≤ g := by
    rw [deltaPlus_def]
    exact max_le (by linarith) (le_trans (aggInvMarginalUtility_nonneg LInv dBar piPlus) hg)
  have hnlt_dp : ¬g < deltaPlus LInv dBar piPlus eUnder := not_lt.mpr hdp_le
  have hnlt_f : ¬g < aggInvMarginalUtility LInv dBar piPlus := not_lt.mpr hg
  have hnlt_psdg : ¬g < aggInvMarginalUtility LInv dBar piPlus - eUnder := not_lt.mpr (by linarith)
  have hz1 : activeDGNetConsumption LInv dBar piPlus piMinus g ≤
      optNetConsumption LInv dBar piPlus piMinus eUnder eOver g := by
    rw [activeDGNetConsumption_def, thm_OptD_netConsumption dBar hCont hPi g,
      optNetConsumption_def, deltaMinus_def]
    simp only [hnlt_f, hnlt_dp, ↓reduceIte]; split_ifs <;> linarith
  have hz2 : passiveSDGNetConsumption LInv dBar piPlus eUnder eOver g ≤
      optNetConsumption LInv dBar piPlus piMinus eUnder eOver g := by
    rw [passiveSDGNetConsumption_eq_threeZone LInv dBar piPlus heUnder heOver g,
      optNetConsumption_def, deltaMinus_def]
    simp only [hnlt_psdg, hnlt_dp, ↓reduceIte]; split_ifs <;> linarith
  have hz3 : passiveDGNetConsumption LInv dBar piPlus g ≤
      passiveSDGNetConsumption LInv dBar piPlus eUnder eOver g := by
    rw [passiveDGNetConsumption_eq,
      passiveSDGNetConsumption_eq_threeZone LInv dBar piPlus heUnder heOver g]
    simp only [hnlt_psdg, ↓reduceIte]; split_ifs <;> linarith
  exact ⟨antitone_utilityNetCost_z LInv dBar hPlus hMinus piAC g hz1,
    antitone_utilityNetCost_z LInv dBar hPlus hMinus piAC g hz2,
    utilityNetCost_activeDG_le_passiveDG dBar hAnti hCont hMinus hPi piAC g,
    antitone_utilityNetCost_z LInv dBar hPlus hMinus piAC g hz3⟩

/-- Cost-shifting to non-PV hours ($g = 0$): when $\pi^+ > 0$, $\underline{e} > 0$, and
$f(\pi^+) > 0$, Passive DG has zero utility net cost at $g = 0$ whereas Active SDG has strictly
positive utility net cost due to battery discharging. -/
theorem utilityNetCost_noPV_shift_pos (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    {piPlus piMinus eUnder eOver piAC : ℝ}
    (hPlus : 0 < piPlus) (heUnder : 0 < eUnder)
    (hf_pos : 0 < aggInvMarginalUtility LInv dBar piPlus) (heOver : 0 ≤ eOver)
    (hPi : aggInvMarginalUtility LInv dBar piPlus ≤ aggInvMarginalUtility LInv dBar piMinus) :
    utilityNetCost LInv dBar piPlus piMinus piAC
        (passiveDGNetConsumption LInv dBar piPlus 0) 0 = 0 ∧
      0 < utilityNetCost LInv dBar piPlus piMinus piAC
        (optNetConsumption LInv dBar piPlus piMinus eUnder eOver 0) 0 := by
  have hpdg0 : utilityNetCost LInv dBar piPlus piMinus piAC
      (passiveDGNetConsumption LInv dBar piPlus 0) 0 = 0 := by
    rw [utilityNetCost_def, billSavings_def, passiveDGNetConsumption_eq, sub_zero, sub_self,
      mul_zero, sub_zero]
  refine ⟨hpdg0, ?_⟩
  have hdm_nn : 0 ≤ deltaMinus LInv dBar piMinus eOver := by rw [deltaMinus_def]; linarith
  have hz0 : optNetConsumption LInv dBar piPlus piMinus eUnder eOver 0 =
      deltaPlus LInv dBar piPlus eUnder := by
    rw [optNetConsumption_def]
    rcases lt_or_ge 0 (deltaPlus LInv dBar piPlus eUnder) with hlt | hle
    · simp [hlt]
    · have hdp0 : deltaPlus LInv dBar piPlus eUnder = 0 :=
        le_antisymm hle (by rw [deltaPlus_def]; exact le_max_right _ _)
      simp [hdm_nn, hdp0]
  have hdp_nn : 0 ≤ deltaPlus LInv dBar piPlus eUnder := by
    rw [deltaPlus_def]; exact le_max_right _ _
  have hdp_lt : deltaPlus LInv dBar piPlus eUnder < aggInvMarginalUtility LInv dBar piPlus := by
    rw [deltaPlus_def]; exact max_lt (by linarith) hf_pos
  rw [hz0, utilityNetCost_def, mul_zero, sub_zero, billSavings_def,
    nemPayment_of_nonneg piPlus piMinus 0 (le_of_lt hf_pos),
    nemPayment_of_nonneg piPlus piMinus 0 hdp_nn]
  nlinarith

end CustomerClassComparison

end Papers.arxiv_2208_09781

end
