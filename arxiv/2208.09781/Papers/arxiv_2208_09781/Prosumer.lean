module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ahmed S. Alahmed, Lang Tong, Qing Zhao,
"Co-Optimizing Distributed Energy Resources in Linear Complexity under Net Energy Metering",
arXiv:2208.09781 (v1), https://arxiv.org/abs/2208.09781 (DOI: 10.1109/TSTE.2024.3417249).
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md.
-/

public import Papers.arxiv_2208_09781.PolicyVerification

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Optimal Prosumer Storage-Consumption Co-Optimization Policy under NEM X

This module formalizes Section III (`prosumer_R1arX.tex`) and Appendix A (`AppendixA_R1arX.tex`)
of Ahmed S. Alahmed, Lang Tong, and Qing Zhao, *Co-Optimizing Distributed Energy Resources in
Linear Complexity under Net Energy Metering* (`arXiv:2208.09781v1`), and connects the closed-form
threshold policy to the multi-stage Markov decision process (MDP) Bellman formulation in
`Papers.«arxiv-2208.09781».Bellman` and `Papers.«arxiv-2208.09781».PolicyVerification`.

## Main declarations

- **Sandwiched salvage value**: `SandwichedSalvage`, `sandwichedSalvage_iff`,
  `tau_mul_gamma_le_gamma_div_rho`.
- **Thresholds & comparative statics**: `deltaPlus`, `deltaMinus`, `sigmaPlus`, `sigmaMinus`,
  `sigmaPlusO`, `sigmaMinusO`, `thm_OptSD_threshold_order`,
  `sigmaPlusO_eq_sigmaMinusO_of_lossless`, `antitone_sigmaPlusO_gamma`, `antitone_sigmaPlus_gamma`,
  `antitone_sigmaMinusO_gamma`, `antitone_sigmaMinus_gamma`, `antitone_sigmaMinusO_tau`,
  `antitone_sigmaMinus_tau`, `monotoneOn_sigmaPlusO_rho`, `monotoneOn_sigmaPlus_rho`.
- **Optimal policies, boundary agreement & single-stage optimality**: `optNetConsumption`,
  `optStorageControl`, `optTotalConsumption`, `optDeviceConsumption`, `optStorageControlLe`,
  `optDeviceConsumptionLe`, `optStorageControl_eq_le_of_pos`, `optDeviceConsumption_eq_le_of_pos`,
  `optStorageControl_eq_le_of_eUnder_le`, `optDeviceConsumption_eq_le_of_eUnder_le`,
  `optDeviceConsumption_mem_consumptionSet`, `optStorageControl_mem_Icc`,
  `optTotalConsumption_eq_sevenZone`, `optTotalConsumption_eq_storageAugmented`,
  `totalConsumption_optDeviceConsumption`, `netConsumption_optDeviceConsumption_optStorageControl`,
  `thm_OptSD_maximizes_stageCooptObjective`, `thm_OptSD_unique_maximizer`,
  `thm_OptNetD_antitone_netConsumption`, `thm_OptNetD_monotone_storageControl`,
  `thm_OptNetD_monotone_totalConsumption`, `thm_OptSD_monotone_deviceConsumption`,
  `monotone_optStorageControl_gamma`, `monotone_optStorageControl_tau`,
  `antitoneOn_optStorageControl_rho`, `thm_OptSD_storageControl_tariff_invariant`.
- **Measurability & multi-stage Bellman MDP optimality**: `measurable_optNetConsumption`,
  `measurable_optStorageControl`, `measurable_optDeviceConsumption_apply`,
  `measurable_optDeviceConsumption`, `optCooptPolicy`, `optCooptPolicy_mem_nslActionSet`,
  `measurable_optCooptPolicy`, `thm_OptSD_policyValue_eq_bellmanValue`,
  `thm_OptSD_policyValue_eq_socConstrainedBellmanValue`, `thm_OptSD_optimal_mdp_policy`.
- **Complementarity, storage given consumption & passive prosumers**:
  `prop_complementarity_netConsumption`, `prop_complementarity_dgAdjustedConsumption`,
  `prop_complementarity_of_maximizer`, `prop_OptS_eq`, `prop_OptS_le_gen`,
  `prop_OptS_maximizes_stageCooptObjective`, `passiveOptStorageControl`,
  `passiveOptStorageControl_eq_threeZone`, `prop_PassivePros_mem_Icc`,
  `prop_PassivePros_minimizes_abs_netConsumption`, `prop_PassivePros_maximizes_stageCooptObjective`.
- **Source discrepancy counterexamples**: `literalDbfAstDeviceConsumption`,
  `errata_thm_OptSD_dbf_ast_discrepancy`, `errata_thm_OptSD_zero_boundary_discrepancy`,
  `errata_prop_PassivePros_twoPoint_discrepancy`.

## Source correspondence & errata

- `prosumer_R1arX.tex`: Eq. (8) (`\label{eq:gamma}`), Proposition 2
  (`\label{prop:complementarity}`), Proposition 3 (Eq. (11), `\label{prop:OptS}`,
  `\label{eq:east}`), Theorem 1 (Eqs. (12)–(14), `\label{thm:OptNetD}`,
  `\label{eq:ft}`–`\label{eq:OptNetConsumption}`), Section III-B, Theorem 2 (Eqs. (15)–(18),
  `\label{thm:OptSD}`, `\label{eq:DeltaSigma}`–`\label{eq:dbf_ast}`, lines 214–215);
  Proposition 1 (Eq. (10), `\label{prop:MVoS}`) is formalized in `Bellman.lean`.
- `AppendixA_R1arX.tex`: Appendix A.C–A.F (`\label{eq:d_ast}`, Proposition 4
  `\label{prop:PassivePros}`, Eq. (44) `\label{eq:PassiveOptimization}`, Eq. (49)
  `\label{eq:PropOptStorage}`).
- Errata: (1) Eq. (18) (`\label{eq:dbf_ast}`) writes $f_{tk}(f_t^{-1}(\gamma / \rho))$ and
  $f_{tk}(f_t^{-1}(\tau \gamma))$ for $f_{tk}(\gamma / \rho)$ and $f_{tk}(\tau \gamma)$
  (`errata_thm_OptSD_dbf_ast_discrepancy`); (2) at $g_t = 0$ when $\underline{e} > f_t(\pi_t^+)$,
  weak inequalities at $\Delta_t^+ = 0$ give $z_t < 0$
  (`errata_thm_OptSD_zero_boundary_discrepancy`); (3) Eq. (44) (`\label{eq:PassiveOptimization}`)
  writes $\{-\underline{e}, \overline{e}\}$ for $[-\underline{e}, \overline{e}]$
  (`errata_prop_PassivePros_twoPoint_discrepancy`).
-/

public section

namespace Papers.arxiv_2208_09781

open MeasureTheory ProbabilityTheory

/-! ### Sandwiched Salvage Value Condition -/

/-- Sandwiched salvage value condition: $\pi^- / \tau \le \gamma \le \rho \pi^+$. -/
def SandwichedSalvage (piPlus piMinus tau rho gamma : ℝ) : Prop :=
  piMinus / tau ≤ gamma ∧ gamma ≤ rho * piPlus

theorem sandwichedSalvage_def (piPlus piMinus tau rho gamma : ℝ) :
    SandwichedSalvage piPlus piMinus tau rho gamma ↔
      piMinus / tau ≤ gamma ∧ gamma ≤ rho * piPlus := Iff.rfl

/-- Marginal-price form $\pi^- \le \tau \gamma$ and $\gamma / \rho \le \pi^+$ for $\tau, \rho > 0$.
-/
@[simp, grind =]
theorem sandwichedSalvage_iff {piPlus piMinus tau rho gamma : ℝ} (htau : 0 < tau) (hrho : 0 < rho) :
    SandwichedSalvage piPlus piMinus tau rho gamma ↔
      piMinus ≤ tau * gamma ∧ gamma / rho ≤ piPlus := by
  rw [sandwichedSalvage_def, div_le_iff₀ htau, div_le_iff₀ hrho, mul_comm gamma tau,
    mul_comm piPlus rho]

/-- For $\tau, \rho \in (0, 1]$ and $\gamma \ge 0$, $\tau \gamma \le \gamma / \rho$. -/
theorem tau_mul_gamma_le_gamma_div_rho {tau rho gamma : ℝ}
    (htau0 : 0 < tau) (htau1 : tau ≤ 1) (hrho0 : 0 < rho) (hrho1 : rho ≤ 1)
    (hgamma : 0 ≤ gamma) : tau * gamma ≤ gamma / rho := by
  rw [le_div_iff₀ hrho0]; nlinarith [show tau * rho ≤ 1 by nlinarith]

/-! ### Six Co-Optimization Decision Thresholds and Comparative Statics -/

section SingleStage

variable {K : ℕ} {U L LInv : Fin K → ℝ → ℝ} {piPlus piMinus tau rho gamma eUnder eOver g : ℝ}

/-- Threshold $\Delta^+ := \max(f(\pi^+) - \underline{e}, 0)$ between net consumption and net zero.
-/
def deltaPlus (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ) (piPlus eUnder : ℝ) : ℝ :=
  max (aggInvMarginalUtility LInv dBar piPlus - eUnder) 0

/-- Threshold $\Delta^- := f(\pi^-) + \overline{e}$ between net zero and net production. -/
def deltaMinus (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ) (piMinus eOver : ℝ) : ℝ :=
  aggInvMarginalUtility LInv dBar piMinus + eOver

/-- Threshold $\sigma^+ := \max(f(\gamma / \rho) - \underline{e}, 0)$ for maximal discharging. -/
noncomputable def sigmaPlus (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ) (gamma rho eUnder : ℝ) : ℝ :=
  max (aggInvMarginalUtility LInv dBar (gamma / rho) - eUnder) 0

/-- Threshold $\sigma^- := f(\tau \gamma) + \overline{e}$ for maximal charging. -/
def sigmaMinus (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ) (gamma tau eOver : ℝ) : ℝ :=
  aggInvMarginalUtility LInv dBar (tau * gamma) + eOver

/-- Threshold $\sigma^{+o} := f(\gamma / \rho)$ between partial discharging and idle storage. -/
noncomputable def sigmaPlusO (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ) (gamma rho : ℝ) : ℝ :=
  aggInvMarginalUtility LInv dBar (gamma / rho)

/-- Threshold $\sigma^{-o} := f(\tau \gamma)$ between idle storage and partial charging. -/
def sigmaMinusO (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ) (gamma tau : ℝ) : ℝ :=
  aggInvMarginalUtility LInv dBar (tau * gamma)

theorem deltaPlus_def (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ) (piPlus eUnder : ℝ) :
    deltaPlus LInv dBar piPlus eUnder =
      max (aggInvMarginalUtility LInv dBar piPlus - eUnder) 0 := by rfl

theorem deltaMinus_def (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ) (piMinus eOver : ℝ) :
    deltaMinus LInv dBar piMinus eOver = aggInvMarginalUtility LInv dBar piMinus + eOver := by rfl

theorem sigmaPlus_def (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ) (gamma rho eUnder : ℝ) :
    sigmaPlus LInv dBar gamma rho eUnder =
      max (aggInvMarginalUtility LInv dBar (gamma / rho) - eUnder) 0 := by rfl

theorem sigmaMinus_def (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ) (gamma tau eOver : ℝ) :
    sigmaMinus LInv dBar gamma tau eOver =
      aggInvMarginalUtility LInv dBar (tau * gamma) + eOver := by rfl

theorem sigmaPlusO_def (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ) (gamma rho : ℝ) :
    sigmaPlusO LInv dBar gamma rho = aggInvMarginalUtility LInv dBar (gamma / rho) := by rfl

theorem sigmaMinusO_def (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ) (gamma tau : ℝ) :
    sigmaMinusO LInv dBar gamma tau = aggInvMarginalUtility LInv dBar (tau * gamma) := by rfl

/-- Under $\pi^- \le \tau \gamma \le \gamma / \rho \le \pi^+$ and $\underline{e}, \overline{e} \ge
0$, $\Delta^+ \le \sigma^+ \le \sigma^{+o} \le \sigma^{-o} \le \sigma^- \le \Delta^-$. -/
theorem thm_OptSD_threshold_order (dBar : Fin K → ℝ) (hAnti : ∀ k, Antitone (LInv k))
    (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver) (hPiMinus : piMinus ≤ tau * gamma)
    (hEff : tau * gamma ≤ gamma / rho) (hPiPlus : gamma / rho ≤ piPlus) :
    deltaPlus LInv dBar piPlus eUnder ≤ sigmaPlus LInv dBar gamma rho eUnder ∧
      sigmaPlus LInv dBar gamma rho eUnder ≤ sigmaPlusO LInv dBar gamma rho ∧
      sigmaPlusO LInv dBar gamma rho ≤ sigmaMinusO LInv dBar gamma tau ∧
      sigmaMinusO LInv dBar gamma tau ≤ sigmaMinus LInv dBar gamma tau eOver ∧
      sigmaMinus LInv dBar gamma tau eOver ≤ deltaMinus LInv dBar piMinus eOver := by
  have hAgg := antitone_aggInvMarginalUtility dBar hAnti
  have h1 := hAgg hPiPlus; have h2 := hAgg hEff; have h3 := hAgg hPiMinus
  simp only [deltaPlus_def, sigmaPlus_def, sigmaPlusO_def, sigmaMinusO_def, sigmaMinus_def,
    deltaMinus_def]
  exact ⟨max_le_max (by linarith) le_rfl,
    max_le (by linarith) (aggInvMarginalUtility_nonneg LInv dBar (gamma / rho)),
    h2, by linarith, by linarith⟩

/-- In the lossless storage case ($\tau = \rho = 1$), $\sigma^{+o} = \sigma^{-o} = f(\gamma)$. -/
theorem sigmaPlusO_eq_sigmaMinusO_of_lossless (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (gamma : ℝ) :
    sigmaPlusO LInv dBar gamma 1 = aggInvMarginalUtility LInv dBar gamma ∧
      sigmaMinusO LInv dBar gamma 1 = aggInvMarginalUtility LInv dBar gamma := by
  simp [sigmaPlusO_def, sigmaMinusO_def]

/-- For $\rho > 0$ and antitone $L_k^{-1}$, $\sigma^{+o}$ is antitone in $\gamma$. -/
theorem antitone_sigmaPlusO_gamma (dBar : Fin K → ℝ) (hAnti : ∀ k, Antitone (LInv k))
    (hrho : 0 < rho) : Antitone (fun gamma ↦ sigmaPlusO LInv dBar gamma rho) := fun _ _ hg ↦
  antitone_aggInvMarginalUtility dBar hAnti (div_le_div_of_nonneg_right hg (le_of_lt hrho))

/-- For $\rho > 0$ and antitone $L_k^{-1}$, $\sigma^+$ is antitone in $\gamma$. -/
theorem antitone_sigmaPlus_gamma (dBar : Fin K → ℝ) (eUnder : ℝ) (hAnti : ∀ k, Antitone (LInv k))
    (hrho : 0 < rho) : Antitone (fun gamma ↦ sigmaPlus LInv dBar gamma rho eUnder) := fun _ _ hg ↦
  max_le_max (sub_le_sub_right (antitone_sigmaPlusO_gamma dBar hAnti hrho hg) eUnder) le_rfl

/-- For $\tau > 0$ and antitone $L_k^{-1}$, $\sigma^{-o}$ is antitone in $\gamma$. -/
theorem antitone_sigmaMinusO_gamma (dBar : Fin K → ℝ) (hAnti : ∀ k, Antitone (LInv k))
    (htau : 0 < tau) : Antitone (fun gamma ↦ sigmaMinusO LInv dBar gamma tau) := fun _ _ hg ↦
  antitone_aggInvMarginalUtility dBar hAnti (mul_le_mul_of_nonneg_left hg (le_of_lt htau))

/-- For $\tau > 0$ and antitone $L_k^{-1}$, $\sigma^-$ is antitone in $\gamma$. -/
theorem antitone_sigmaMinus_gamma (dBar : Fin K → ℝ) (eOver : ℝ) (hAnti : ∀ k, Antitone (LInv k))
    (htau : 0 < tau) : Antitone (fun gamma ↦ sigmaMinus LInv dBar gamma tau eOver) := by
  intro _ _ hg; simp only [sigmaMinus_def, ← sigmaMinusO_def]
  linarith [antitone_sigmaMinusO_gamma dBar hAnti htau hg]

/-- For $\gamma \ge 0$ and antitone $L_k^{-1}$, $\sigma^{-o}$ is antitone in $\tau$. -/
theorem antitone_sigmaMinusO_tau (dBar : Fin K → ℝ) (hAnti : ∀ k, Antitone (LInv k))
    (hgamma : 0 ≤ gamma) : Antitone (fun tau ↦ sigmaMinusO LInv dBar gamma tau) := fun _ _ ht ↦
  antitone_aggInvMarginalUtility dBar hAnti (mul_le_mul_of_nonneg_right ht hgamma)

/-- For $\gamma \ge 0$ and antitone $L_k^{-1}$, $\sigma^-$ is antitone in $\tau$. -/
theorem antitone_sigmaMinus_tau (dBar : Fin K → ℝ) (eOver : ℝ) (hAnti : ∀ k, Antitone (LInv k))
    (hgamma : 0 ≤ gamma) : Antitone (fun tau ↦ sigmaMinus LInv dBar gamma tau eOver) := by
  intro _ _ ht; simp only [sigmaMinus_def, ← sigmaMinusO_def]
  linarith [antitone_sigmaMinusO_tau dBar hAnti hgamma ht]

/-- For $\gamma \ge 0$ and antitone $L_k^{-1}$, $\sigma^{+o}$ is monotone in $\rho > 0$. -/
theorem monotoneOn_sigmaPlusO_rho (dBar : Fin K → ℝ) (hAnti : ∀ k, Antitone (LInv k))
    (hgamma : 0 ≤ gamma) : MonotoneOn (fun rho ↦ sigmaPlusO LInv dBar gamma rho) (Set.Ioi 0) :=
  fun _ hρ₁ _ _ hρ ↦ antitone_aggInvMarginalUtility dBar hAnti
    (div_le_div_of_nonneg_left hgamma hρ₁ hρ)

/-- For $\gamma \ge 0$ and antitone $L_k^{-1}$, $\sigma^+$ is monotone in $\rho > 0$. -/
theorem monotoneOn_sigmaPlus_rho (dBar : Fin K → ℝ) (eUnder : ℝ) (hAnti : ∀ k, Antitone (LInv k))
    (hgamma : 0 ≤ gamma) :
    MonotoneOn (fun rho ↦ sigmaPlus LInv dBar gamma rho eUnder) (Set.Ioi 0) :=
  fun _ hρ₁ _ hρ₂ hρ ↦ max_le_max
    (sub_le_sub_right (monotoneOn_sigmaPlusO_rho dBar hAnti hgamma hρ₁ hρ₂ hρ) eUnder) le_rfl

/-! ### Optimal Net Consumption, Storage Operation, and Device Schedules -/

/-- Optimal net consumption schedule $z^\ast(g)$ with three renewable generation zones. -/
noncomputable def optNetConsumption (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus eUnder eOver g : ℝ) : ℝ :=
  if g < deltaPlus LInv dBar piPlus eUnder then deltaPlus LInv dBar piPlus eUnder - g
  else if g ≤ deltaMinus LInv dBar piMinus eOver then 0
  else deltaMinus LInv dBar piMinus eOver - g

/-- Optimal storage control schedule $e^\ast(g)$ across the five storage regimes. -/
noncomputable def optStorageControl (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (tau rho gamma eUnder eOver g : ℝ) : ℝ :=
  if g < sigmaPlus LInv dBar gamma rho eUnder then -eUnder
  else if g ≤ sigmaPlusO LInv dBar gamma rho then g - sigmaPlusO LInv dBar gamma rho
  else if g ≤ sigmaMinusO LInv dBar gamma tau then 0
  else if g ≤ sigmaMinus LInv dBar gamma tau eOver then g - sigmaMinusO LInv dBar gamma tau
  else eOver

/-- Optimal total consumption schedule $d^\ast(g) = z^\ast(g) - e^\ast(g) + g$. -/
noncomputable def optTotalConsumption (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus tau rho gamma eUnder eOver g : ℝ) : ℝ :=
  optNetConsumption LInv dBar piPlus piMinus eUnder eOver g -
    optStorageControl LInv dBar tau rho gamma eUnder eOver g + g

/-- Optimal individual device consumption schedule $d_k^\ast(g)$ across all seven zones. -/
noncomputable def optDeviceConsumption (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus tau rho gamma eUnder eOver g : ℝ) (k : Fin K) : ℝ :=
  if g < deltaPlus LInv dBar piPlus eUnder then invMarginalUtility LInv dBar k piPlus
  else if g < sigmaPlus LInv dBar gamma rho eUnder then
    invMarginalUtility LInv dBar k (aggInvMarginalUtilityInv LInv dBar (g + eUnder))
  else if g ≤ sigmaPlusO LInv dBar gamma rho then invMarginalUtility LInv dBar k (gamma / rho)
  else if g ≤ sigmaMinusO LInv dBar gamma tau then
    invMarginalUtility LInv dBar k (aggInvMarginalUtilityInv LInv dBar g)
  else if g ≤ sigmaMinus LInv dBar gamma tau eOver then invMarginalUtility LInv dBar k (tau * gamma)
  else if g ≤ deltaMinus LInv dBar piMinus eOver then
    invMarginalUtility LInv dBar k (aggInvMarginalUtilityInv LInv dBar (g - eOver))
  else invMarginalUtility LInv dBar k piMinus

/-- Weak-inequality boundary variant of `optStorageControl` using $g \le \sigma^+$. -/
noncomputable abbrev optStorageControlLe (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (tau rho gamma eUnder eOver g : ℝ) : ℝ :=
  if g ≤ sigmaPlus LInv dBar gamma rho eUnder then -eUnder
  else if g ≤ sigmaPlusO LInv dBar gamma rho then g - sigmaPlusO LInv dBar gamma rho
  else if g ≤ sigmaMinusO LInv dBar gamma tau then 0
  else if g ≤ sigmaMinus LInv dBar gamma tau eOver then g - sigmaMinusO LInv dBar gamma tau
  else eOver

/-- Weak-inequality boundary variant of `optDeviceConsumption` using $g \le \Delta^+$ and
$g \le \sigma^+$. -/
noncomputable abbrev optDeviceConsumptionLe (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus tau rho gamma eUnder eOver g : ℝ) (k : Fin K) : ℝ :=
  if g ≤ deltaPlus LInv dBar piPlus eUnder then invMarginalUtility LInv dBar k piPlus
  else if g ≤ sigmaPlus LInv dBar gamma rho eUnder then
    invMarginalUtility LInv dBar k (aggInvMarginalUtilityInv LInv dBar (g + eUnder))
  else if g ≤ sigmaPlusO LInv dBar gamma rho then invMarginalUtility LInv dBar k (gamma / rho)
  else if g ≤ sigmaMinusO LInv dBar gamma tau then
    invMarginalUtility LInv dBar k (aggInvMarginalUtilityInv LInv dBar g)
  else if g ≤ sigmaMinus LInv dBar gamma tau eOver then invMarginalUtility LInv dBar k (tau * gamma)
  else if g ≤ deltaMinus LInv dBar piMinus eOver then
    invMarginalUtility LInv dBar k (aggInvMarginalUtilityInv LInv dBar (g - eOver))
  else invMarginalUtility LInv dBar k piMinus

theorem optNetConsumption_def (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus eUnder eOver g : ℝ) :
    optNetConsumption LInv dBar piPlus piMinus eUnder eOver g =
      if g < deltaPlus LInv dBar piPlus eUnder then deltaPlus LInv dBar piPlus eUnder - g
      else if g ≤ deltaMinus LInv dBar piMinus eOver then 0
      else deltaMinus LInv dBar piMinus eOver - g := by rfl

theorem optStorageControl_def (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (tau rho gamma eUnder eOver g : ℝ) :
    optStorageControl LInv dBar tau rho gamma eUnder eOver g =
      if g < sigmaPlus LInv dBar gamma rho eUnder then -eUnder
      else if g ≤ sigmaPlusO LInv dBar gamma rho then g - sigmaPlusO LInv dBar gamma rho
      else if g ≤ sigmaMinusO LInv dBar gamma tau then 0
      else if g ≤ sigmaMinus LInv dBar gamma tau eOver then g - sigmaMinusO LInv dBar gamma tau
      else eOver := by rfl

theorem optTotalConsumption_def (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus tau rho gamma eUnder eOver g : ℝ) :
    optTotalConsumption LInv dBar piPlus piMinus tau rho gamma eUnder eOver g =
      optNetConsumption LInv dBar piPlus piMinus eUnder eOver g -
        optStorageControl LInv dBar tau rho gamma eUnder eOver g + g := by rfl

theorem optDeviceConsumption_def (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus tau rho gamma eUnder eOver g : ℝ) (k : Fin K) :
    optDeviceConsumption LInv dBar piPlus piMinus tau rho gamma eUnder eOver g k =
      if g < deltaPlus LInv dBar piPlus eUnder then invMarginalUtility LInv dBar k piPlus
      else if g < sigmaPlus LInv dBar gamma rho eUnder then
        invMarginalUtility LInv dBar k (aggInvMarginalUtilityInv LInv dBar (g + eUnder))
      else if g ≤ sigmaPlusO LInv dBar gamma rho then invMarginalUtility LInv dBar k (gamma / rho)
      else if g ≤ sigmaMinusO LInv dBar gamma tau then
        invMarginalUtility LInv dBar k (aggInvMarginalUtilityInv LInv dBar g)
      else if g ≤ sigmaMinus LInv dBar gamma tau eOver then
        invMarginalUtility LInv dBar k (tau * gamma)
      else if g ≤ deltaMinus LInv dBar piMinus eOver then
        invMarginalUtility LInv dBar k (aggInvMarginalUtilityInv LInv dBar (g - eOver))
      else invMarginalUtility LInv dBar k piMinus := by rfl

private lemma lt_max_zero_iff_of_nonneg {x : ℝ} (hg : 0 ≤ g) : g < max x 0 ↔ g < x := by
  simp only [max_def]; split_ifs <;> constructor <;> intro <;> linarith

private lemma eq_sub_of_pos_eq_max_zero {x : ℝ} (hg : 0 < g) (heq : g = max x 0) : g = x := by
  simp only [max_def] at heq; split_ifs at heq <;> linarith

private lemma optStorageControl_eq_le_aux (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (tau rho gamma eOver : ℝ) (heUnder : 0 ≤ eUnder)
    (hBd : g = sigmaPlus LInv dBar gamma rho eUnder →
      g = aggInvMarginalUtility LInv dBar (gamma / rho) - eUnder) :
    optStorageControl LInv dBar tau rho gamma eUnder eOver g =
      optStorageControlLe LInv dBar tau rho gamma eUnder eOver g := by
  rw [optStorageControl_def]; dsimp only [optStorageControlLe]
  rcases eq_or_ne g (sigmaPlus LInv dBar gamma rho eUnder) with heq | hne
  · have hg_eq := hBd heq
    have hnlt : ¬g < sigmaPlus LInv dBar gamma rho eUnder := by linarith
    have hleO : g ≤ sigmaPlusO LInv dBar gamma rho := by simp only [sigmaPlusO_def]; linarith
    simp only [hnlt, le_of_eq heq, hleO, ↓reduceIte]; rw [sigmaPlusO_def]; linarith
  · simp [show (g < sigmaPlus LInv dBar gamma rho eUnder) ↔
      (g ≤ sigmaPlus LInv dBar gamma rho eUnder) from ⟨le_of_lt, fun h ↦ lt_of_le_of_ne h hne⟩]

private lemma optDeviceConsumption_eq_le_aux (dBar : Fin K → ℝ) (hAnti : ∀ k, Antitone (LInv k))
    (heUnder : 0 ≤ eUnder) (hPiPlus : gamma / rho ≤ piPlus)
    (hDeltaBd : g = deltaPlus LInv dBar piPlus eUnder →
      g = aggInvMarginalUtility LInv dBar piPlus - eUnder)
    (hSigmaBd : g = sigmaPlus LInv dBar gamma rho eUnder →
      g = aggInvMarginalUtility LInv dBar (gamma / rho) - eUnder) (k : Fin K) :
    optDeviceConsumption LInv dBar piPlus piMinus tau rho gamma eUnder eOver g k =
      optDeviceConsumptionLe LInv dBar piPlus piMinus tau rho gamma eUnder eOver g k := by
  have h1 := antitone_aggInvMarginalUtility dBar hAnti hPiPlus
  have hds : deltaPlus LInv dBar piPlus eUnder ≤ sigmaPlus LInv dBar gamma rho eUnder := by
    simp only [deltaPlus_def, sigmaPlus_def]; exact max_le_max (by linarith) le_rfl
  rw [optDeviceConsumption_def]; dsimp only [optDeviceConsumptionLe]
  set rest :=
    if g ≤ sigmaPlusO LInv dBar gamma rho then invMarginalUtility LInv dBar k (gamma / rho)
    else if g ≤ sigmaMinusO LInv dBar gamma tau then
      invMarginalUtility LInv dBar k (aggInvMarginalUtilityInv LInv dBar g)
    else if g ≤ sigmaMinus LInv dBar gamma tau eOver then
      invMarginalUtility LInv dBar k (tau * gamma)
    else if g ≤ deltaMinus LInv dBar piMinus eOver then
      invMarginalUtility LInv dBar k (aggInvMarginalUtilityInv LInv dBar (g - eOver))
    else invMarginalUtility LInv dBar k piMinus
  have hStep2 :
      (if g < sigmaPlus LInv dBar gamma rho eUnder then
        invMarginalUtility LInv dBar k (aggInvMarginalUtilityInv LInv dBar (g + eUnder))
      else rest) =
      (if g ≤ sigmaPlus LInv dBar gamma rho eUnder then
        invMarginalUtility LInv dBar k (aggInvMarginalUtilityInv LInv dBar (g + eUnder))
      else rest) := by
    rcases eq_or_ne g (sigmaPlus LInv dBar gamma rho eUnder) with heq | hne
    · have hg_s := hSigmaBd heq
      have hn2 : ¬g < sigmaPlus LInv dBar gamma rho eUnder := by linarith
      have hleO : g ≤ sigmaPlusO LInv dBar gamma rho := by simp only [sigmaPlusO_def]; linarith
      simp only [hn2, le_of_eq heq, ↓reduceIte, rest, hleO,
        show g + eUnder = aggInvMarginalUtility LInv dBar (gamma / rho) by linarith]
      exact (invMarginalUtility_aggInvMarginalUtilityInv_aggInvMarginalUtility hAnti
        (gamma / rho) k).symm
    · simp [show (g < sigmaPlus LInv dBar gamma rho eUnder) ↔
        (g ≤ sigmaPlus LInv dBar gamma rho eUnder) from ⟨le_of_lt, fun h ↦ lt_of_le_of_ne h hne⟩]
  rw [hStep2]
  rcases eq_or_ne g (deltaPlus LInv dBar piPlus eUnder) with heq | hne
  · have hg_d := hDeltaBd heq
    have hn1 : ¬g < deltaPlus LInv dBar piPlus eUnder := by linarith
    simp only [hn1, le_of_eq heq, heq ▸ hds, ↓reduceIte,
      show g + eUnder = aggInvMarginalUtility LInv dBar piPlus by linarith]
    exact invMarginalUtility_aggInvMarginalUtilityInv_aggInvMarginalUtility hAnti piPlus k
  · simp [show (g < deltaPlus LInv dBar piPlus eUnder) ↔
      (g ≤ deltaPlus LInv dBar piPlus eUnder) from ⟨le_of_lt, fun h ↦ lt_of_le_of_ne h hne⟩]

/-- For $g > 0$ and $\underline{e} \ge 0$, `optStorageControl` equals `optStorageControlLe`. -/
theorem optStorageControl_eq_le_of_pos (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (tau rho gamma eOver : ℝ) (heUnder : 0 ≤ eUnder) (hg : 0 < g) :
    optStorageControl LInv dBar tau rho gamma eUnder eOver g =
      optStorageControlLe LInv dBar tau rho gamma eUnder eOver g :=
  optStorageControl_eq_le_aux LInv dBar tau rho gamma eOver heUnder
    fun heq ↦ eq_sub_of_pos_eq_max_zero hg (sigmaPlus_def LInv dBar gamma rho eUnder ▸ heq)

/-- For $g > 0$, $\underline{e} \ge 0$, and $\gamma / \rho \le \pi^+$, `optDeviceConsumption`
equals `optDeviceConsumptionLe`. -/
theorem optDeviceConsumption_eq_le_of_pos (dBar : Fin K → ℝ) (hAnti : ∀ k, Antitone (LInv k))
    (heUnder : 0 ≤ eUnder) (hPiPlus : gamma / rho ≤ piPlus) (hg : 0 < g) (k : Fin K) :
    optDeviceConsumption LInv dBar piPlus piMinus tau rho gamma eUnder eOver g k =
      optDeviceConsumptionLe LInv dBar piPlus piMinus tau rho gamma eUnder eOver g k :=
  optDeviceConsumption_eq_le_aux dBar hAnti heUnder hPiPlus
    (fun heq ↦ eq_sub_of_pos_eq_max_zero hg (deltaPlus_def LInv dBar piPlus eUnder ▸ heq))
    (fun heq ↦ eq_sub_of_pos_eq_max_zero hg (sigmaPlus_def LInv dBar gamma rho eUnder ▸ heq)) k

/-- When $0 \le \underline{e} \le f(\pi^+)$ and $\gamma / \rho \le \pi^+$, `optStorageControl`
equals `optStorageControlLe` for every $g \in \mathbb{R}$. -/
theorem optStorageControl_eq_le_of_eUnder_le (dBar : Fin K → ℝ) (eOver : ℝ)
    (hAnti : ∀ k, Antitone (LInv k)) (heUnder : 0 ≤ eUnder) (hPiPlus : gamma / rho ≤ piPlus)
    (heUnder_le : eUnder ≤ aggInvMarginalUtility LInv dBar piPlus) (g : ℝ) :
    optStorageControl LInv dBar tau rho gamma eUnder eOver g =
      optStorageControlLe LInv dBar tau rho gamma eUnder eOver g :=
  optStorageControl_eq_le_aux LInv dBar tau rho gamma eOver heUnder fun heq ↦
    heq.trans (max_eq_left (sub_nonneg.mpr (le_trans heUnder_le
      (antitone_aggInvMarginalUtility dBar hAnti hPiPlus))))

/-- When $0 \le \underline{e} \le f(\pi^+)$ and $\gamma / \rho \le \pi^+$, `optDeviceConsumption`
equals `optDeviceConsumptionLe` for every $g \in \mathbb{R}$. -/
theorem optDeviceConsumption_eq_le_of_eUnder_le (dBar : Fin K → ℝ)
    (hAnti : ∀ k, Antitone (LInv k)) (heUnder : 0 ≤ eUnder) (hPiPlus : gamma / rho ≤ piPlus)
    (heUnder_le : eUnder ≤ aggInvMarginalUtility LInv dBar piPlus) (g : ℝ) (k : Fin K) :
    optDeviceConsumption LInv dBar piPlus piMinus tau rho gamma eUnder eOver g k =
      optDeviceConsumptionLe LInv dBar piPlus piMinus tau rho gamma eUnder eOver g k :=
  optDeviceConsumption_eq_le_aux dBar hAnti heUnder hPiPlus
    (fun heq ↦ heq.trans (max_eq_left (sub_nonneg.mpr heUnder_le)))
    (fun heq ↦ heq.trans (max_eq_left (sub_nonneg.mpr (le_trans heUnder_le
      (antitone_aggInvMarginalUtility dBar hAnti hPiPlus))))) k

/-- For $\overline{d} \succeq 0$, `optDeviceConsumption` lies in $\mathcal{D}$. -/
theorem optDeviceConsumption_mem_consumptionSet (LInv : Fin K → ℝ → ℝ)
    {dBar : Fin K → ℝ} (hdBar : ∀ k, 0 ≤ dBar k)
    (piPlus piMinus tau rho gamma eUnder eOver g : ℝ) :
    optDeviceConsumption LInv dBar piPlus piMinus tau rho gamma eUnder eOver g ∈
      consumptionSet dBar := by
  rw [mem_consumptionSet_iff]; intro k; rw [optDeviceConsumption_def]
  split_ifs <;> exact invMarginalUtility_mem_Icc LInv (hdBar k) _

/-- For $\underline{e}, \overline{e} \ge 0$, `optStorageControl` lies in $[-\underline{e},
\overline{e}]$. -/
theorem optStorageControl_mem_Icc (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (tau rho gamma : ℝ) (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver) (g : ℝ) :
    optStorageControl LInv dBar tau rho gamma eUnder eOver g ∈ Set.Icc (-eUnder) eOver := by
  simp only [optStorageControl_def, sigmaPlus_def, sigmaPlusO_def, sigmaMinusO_def, sigmaMinus_def,
    max_def]
  split_ifs <;> exact ⟨by linarith, by linarith⟩

/-- Explicit seven-zone piecewise-linear formula for `optTotalConsumption` on $g \ge 0$. -/
theorem optTotalConsumption_eq_sevenZone (dBar : Fin K → ℝ) (hAnti : ∀ k, Antitone (LInv k))
    (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver) (hPiMinus : piMinus ≤ tau * gamma)
    (hEff : tau * gamma ≤ gamma / rho) (hPiPlus : gamma / rho ≤ piPlus) (hg : 0 ≤ g) :
    optTotalConsumption LInv dBar piPlus piMinus tau rho gamma eUnder eOver g =
      if g < deltaPlus LInv dBar piPlus eUnder then aggInvMarginalUtility LInv dBar piPlus
      else if g < sigmaPlus LInv dBar gamma rho eUnder then g + eUnder
      else if g ≤ sigmaPlusO LInv dBar gamma rho then aggInvMarginalUtility LInv dBar (gamma / rho)
      else if g ≤ sigmaMinusO LInv dBar gamma tau then g
      else if g ≤ sigmaMinus LInv dBar gamma tau eOver then
        aggInvMarginalUtility LInv dBar (tau * gamma)
      else if g ≤ deltaMinus LInv dBar piMinus eOver then g - eOver
      else aggInvMarginalUtility LInv dBar piMinus := by
  have hAgg := antitone_aggInvMarginalUtility dBar hAnti
  have h1 := hAgg hPiPlus; have h2 := hAgg hEff; have h3 := hAgg hPiMinus
  have hPos := aggInvMarginalUtility_nonneg LInv dBar (gamma / rho)
  rw [optTotalConsumption_def, optNetConsumption_def, optStorageControl_def]
  simp only [deltaPlus_def, sigmaPlus_def, sigmaPlusO_def, sigmaMinusO_def, sigmaMinus_def,
    deltaMinus_def, max_def]
  split_ifs <;> linarith

/-- Storage-augmented renewable representation on $g \ge 0$:
$d^\ast(g) = \max(f(\pi^+), \min(f(\pi^-), g - e^\ast(g)))$. -/
theorem optTotalConsumption_eq_storageAugmented (dBar : Fin K → ℝ) (hAnti : ∀ k, Antitone (LInv k))
    (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver) (hPiMinus : piMinus ≤ tau * gamma)
    (hEff : tau * gamma ≤ gamma / rho) (hPiPlus : gamma / rho ≤ piPlus) (hg : 0 ≤ g) :
    optTotalConsumption LInv dBar piPlus piMinus tau rho gamma eUnder eOver g =
      max (aggInvMarginalUtility LInv dBar piPlus)
        (min (aggInvMarginalUtility LInv dBar piMinus)
          (g - optStorageControl LInv dBar tau rho gamma eUnder eOver g)) := by
  obtain ⟨hOrd1, _, _, _, _⟩ :=
    thm_OptSD_threshold_order dBar hAnti heUnder heOver hPiMinus hEff hPiPlus
  have hAgg := antitone_aggInvMarginalUtility dBar hAnti
  have h1 := hAgg hPiPlus; have h2 := hAgg hEff; have h3 := hAgg hPiMinus
  rw [optTotalConsumption_eq_sevenZone dBar hAnti heUnder heOver hPiMinus hEff hPiPlus hg,
    optStorageControl_def]
  by_cases c1 : g < deltaPlus LInv dBar piPlus eUnder
  · have hlt := (lt_max_zero_iff_of_nonneg hg).mp (deltaPlus_def LInv dBar piPlus eUnder ▸ c1)
    simp only [c1, lt_of_lt_of_le c1 hOrd1, ↓reduceIte]
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  · by_cases c2 : g < sigmaPlus LInv dBar gamma rho eUnder
    · have hge := not_lt.mp fun h ↦ c1 ((lt_max_zero_iff_of_nonneg hg).mpr h)
      have hlt := (lt_max_zero_iff_of_nonneg hg).mp (sigmaPlus_def LInv dBar gamma rho eUnder ▸ c2)
      simp only [c1, c2, ↓reduceIte]
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]; ring
    · by_cases c3 : g ≤ sigmaPlusO LInv dBar gamma rho
      · simp only [c1, c2, c3, ↓reduceIte]; simp only [sigmaPlusO_def, sub_sub_cancel]
        rw [min_eq_right (le_trans h2 h3), max_eq_right h1]
      · by_cases c4 : g ≤ sigmaMinusO LInv dBar gamma tau
        · simp only [c1, c2, c3, c4, ↓reduceIte, sub_zero]
          simp only [sigmaPlusO_def, sigmaMinusO_def] at c3 c4
          rw [min_eq_right (by linarith), max_eq_right (by linarith)]
        · by_cases c5 : g ≤ sigmaMinus LInv dBar gamma tau eOver
          · simp only [c1, c2, c3, c4, c5, ↓reduceIte]; simp only [sigmaMinusO_def, sub_sub_cancel]
            rw [min_eq_right h3, max_eq_right (le_trans h1 h2)]
          · simp only [c1, c2, c3, c4, c5, ↓reduceIte]; simp only [sigmaMinus_def] at c5
            by_cases c6 : g ≤ deltaMinus LInv dBar piMinus eOver <;>
              simp only [c6, ↓reduceIte] <;> simp only [deltaMinus_def] at c6
            · rw [min_eq_right (by linarith), max_eq_right (by linarith)]
            · rw [min_eq_left (by linarith), max_eq_right (le_trans h1 (le_trans h2 h3))]

private lemma optDeviceConsumption_eq_comp_optTotalConsumption (dBar : Fin K → ℝ)
    (hAnti : ∀ k, Antitone (LInv k)) (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver)
    (hPiMinus : piMinus ≤ tau * gamma) (hEff : tau * gamma ≤ gamma / rho)
    (hPiPlus : gamma / rho ≤ piPlus) (hg : 0 ≤ g) :
    (∀ k, optDeviceConsumption LInv dBar piPlus piMinus tau rho gamma eUnder eOver g k =
      invMarginalUtility LInv dBar k (aggInvMarginalUtilityInv LInv dBar
        (optTotalConsumption LInv dBar piPlus piMinus tau rho gamma eUnder eOver g))) ∧
      optTotalConsumption LInv dBar piPlus piMinus tau rho gamma eUnder eOver g ∈
        Set.Icc (aggInvMarginalUtility LInv dBar piPlus)
          (aggInvMarginalUtility LInv dBar piMinus) := by
  have hPi_le : piMinus ≤ piPlus := le_trans hPiMinus (le_trans hEff hPiPlus)
  refine ⟨fun k ↦ ?_, ?_⟩
  · rw [optTotalConsumption_eq_sevenZone dBar hAnti heUnder heOver hPiMinus hEff hPiPlus hg,
      optDeviceConsumption_def]
    split_ifs <;> first | rfl | exact
      (invMarginalUtility_aggInvMarginalUtilityInv_aggInvMarginalUtility hAnti _ k).symm
  · rw [optTotalConsumption_eq_storageAugmented dBar hAnti heUnder heOver hPiMinus hEff hPiPlus hg]
    exact ⟨le_max_left _ _, max_le (antitone_aggInvMarginalUtility dBar hAnti hPi_le)
      (min_le_left _ _)⟩

/-- For all $g \ge 0$, $\sum_{k=1}^K d_k^\ast(g) = d^\ast(g)$. -/
theorem totalConsumption_optDeviceConsumption (dBar : Fin K → ℝ)
    (hAnti : ∀ k, Antitone (LInv k)) (hCont : ∀ k, Continuous (LInv k))
    (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver) (hPiMinus : piMinus ≤ tau * gamma)
    (hEff : tau * gamma ≤ gamma / rho) (hPiPlus : gamma / rho ≤ piPlus) (hg : 0 ≤ g) :
    totalConsumption
        (optDeviceConsumption LInv dBar piPlus piMinus tau rho gamma eUnder eOver g) =
      optTotalConsumption LInv dBar piPlus piMinus tau rho gamma eUnder eOver g := by
  obtain ⟨hComp, hMem⟩ := optDeviceConsumption_eq_comp_optTotalConsumption dBar hAnti heUnder
    heOver hPiMinus hEff hPiPlus hg
  rw [totalConsumption_def]; simp_rw [hComp, ← aggInvMarginalUtility_def]
  exact aggInvMarginalUtility_aggInvMarginalUtilityInv hCont
    (le_trans hPiMinus (le_trans hEff hPiPlus)) hMem

/-- For all $g \ge 0$, $\mathbf{1}^\top d^\ast(g) + e^\ast(g) - g = z^\ast(g)$. -/
theorem netConsumption_optDeviceConsumption_optStorageControl (dBar : Fin K → ℝ)
    (hAnti : ∀ k, Antitone (LInv k)) (hCont : ∀ k, Continuous (LInv k))
    (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver) (hPiMinus : piMinus ≤ tau * gamma)
    (hEff : tau * gamma ≤ gamma / rho) (hPiPlus : gamma / rho ≤ piPlus) (hg : 0 ≤ g) :
    netConsumption
        (optDeviceConsumption LInv dBar piPlus piMinus tau rho gamma eUnder eOver g)
        (optStorageControl LInv dBar tau rho gamma eUnder eOver g) g =
      optNetConsumption LInv dBar piPlus piMinus eUnder eOver g := by
  rw [netConsumption_def,
    totalConsumption_optDeviceConsumption dBar hAnti hCont heUnder heOver hPiMinus hEff hPiPlus hg,
    optTotalConsumption_def]; ring

private lemma exists_lam_invMarginalUtility {dBar : Fin K → ℝ}
    (hAnti : ∀ k, Antitone (LInv k)) (hCont : ∀ k, Continuous (LInv k)) {a b y : ℝ}
    (hab : a ≤ b) (hy : y ∈ Set.Icc (aggInvMarginalUtility LInv dBar b)
      (aggInvMarginalUtility LInv dBar a)) :
    ∃ lam ∈ Set.Icc a b, ∀ k,
      invMarginalUtility LInv dBar k (aggInvMarginalUtilityInv LInv dBar y) =
        invMarginalUtility LInv dBar k lam := by
  rcases exists_aggInvMarginalUtility_eq_of_mem_Icc hCont hab hy with ⟨lam, hlam, heq⟩
  exact ⟨lam, hlam, fun k ↦ by
    rw [← heq]; exact invMarginalUtility_aggInvMarginalUtilityInv_aggInvMarginalUtility hAnti lam k⟩

private lemma exists_shadow_price_optSD {dBar : Fin K → ℝ}
    (hAnti : ∀ k, Antitone (L k)) (hRightInv : ∀ k, Function.RightInverse (LInv k) (L k))
    (hCont : ∀ k, Continuous (LInv k)) (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver)
    (hPiMinus : piMinus ≤ tau * gamma) (hEff : tau * gamma ≤ gamma / rho)
    (hPiPlus : gamma / rho ≤ piPlus) (hg : 0 ≤ g) :
    let dStar := optDeviceConsumption LInv dBar piPlus piMinus tau rho gamma eUnder eOver g
    let eStar := optStorageControl LInv dBar tau rho gamma eUnder eOver g
    let zStar := netConsumption dStar eStar g
    ∃ lam ∈ Set.Icc piMinus piPlus,
      (∀ k, dStar k = invMarginalUtility LInv dBar k lam) ∧
      (∀ e ∈ Set.Icc (-eUnder) eOver,
        gamma * socDelta tau rho e - lam * e ≤ gamma * socDelta tau rho eStar - lam * eStar) ∧
      nemPayment piPlus piMinus 0 zStar - lam * zStar = 0 ∧
      (piMinus < tau * gamma → gamma / rho < piPlus →
        ∀ e ∈ Set.Icc (-eUnder) eOver, e ≠ eStar →
          gamma * socDelta tau rho e - lam * e < gamma * socDelta tau rho eStar - lam * eStar ∨
          (zStar = 0 ∧ piMinus < lam ∧ lam < piPlus)) := by
  have hAntiInv : ∀ k, Antitone (LInv k) :=
    fun k ↦ antitone_of_antitone_rightInverse (hAnti k) (hRightInv k)
  obtain ⟨hOrd1, hOrd2, hOrd3, hOrd4, hOrd5⟩ :=
    thm_OptSD_threshold_order dBar hAntiInv heUnder heOver hPiMinus hEff hPiPlus
  intro dStar eStar zStar
  have hzStar_eq : zStar = optNetConsumption LInv dBar piPlus piMinus eUnder eOver g :=
    netConsumption_optDeviceConsumption_optStorageControl dBar hAntiInv hCont heUnder heOver
      hPiMinus hEff hPiPlus hg
  by_cases h1 : g < deltaPlus LInv dBar piPlus eUnder
  · have heStar : eStar = -eUnder := by simp [eStar, optStorageControl_def, lt_of_lt_of_le h1 hOrd1]
    have hz_nn : 0 ≤ zStar := by
      rw [hzStar_eq, optNetConsumption_def]; simp only [h1, ↓reduceIte]; linarith
    refine ⟨piPlus, ⟨le_trans hPiMinus (le_trans hEff hPiPlus), le_rfl⟩,
      fun k ↦ by simp [dStar, optDeviceConsumption_def, h1],
      fun e he ↦ heStar ▸ (storage_lagrangian_le_of_discharge heUnder hEff hPiPlus he.1).1,
      nemPayment_sub_piPlus_mul_eq_zero_of_nonneg piPlus piMinus hz_nn,
      fun _ hlt e he hne ↦ Or.inl ?_⟩
    rw [heStar] at hne ⊢
    exact (storage_lagrangian_le_of_discharge heUnder hEff hPiPlus he.1).2 hlt hne
  · by_cases h6 : g ≤ deltaMinus LInv dBar piMinus eOver
    · have hz0 : zStar = 0 := by rw [hzStar_eq, optNetConsumption_def]; simp [h1, h6]
      have h_nem (lam : ℝ) := nemPayment_sub_lam_mul_eq_zero_of_zero piPlus piMinus lam hz0
      by_cases h2 : g < sigmaPlus LInv dBar gamma rho eUnder
      · have heStar : eStar = -eUnder := by simp [eStar, optStorageControl_def, h2]
        have hge := not_lt.mp fun h ↦ h1 ((lt_max_zero_iff_of_nonneg hg).mpr h)
        have hlt :=
          (lt_max_zero_iff_of_nonneg hg).mp (sigmaPlus_def LInv dBar gamma rho eUnder ▸ h2)
        rcases exists_lam_invMarginalUtility hAntiInv hCont hPiPlus
            (y := g + eUnder) ⟨by linarith, by linarith⟩ with ⟨lam, hlam, hd_eq⟩
        refine ⟨lam, ⟨le_trans hPiMinus (le_trans hEff hlam.1), hlam.2⟩,
          fun k ↦ by simp [dStar, optDeviceConsumption_def, h1, h2, hd_eq k],
          fun e he ↦ heStar ▸ (storage_lagrangian_le_of_discharge heUnder hEff hlam.1 he.1).1,
          h_nem lam, fun _ _ e he hne ↦ ?_⟩
        rcases eq_or_lt_of_le hlam.1 with _ | h_lt
        · exact Or.inr ⟨hz0, by linarith, by linarith⟩
        · rw [heStar] at hne ⊢
          exact Or.inl ((storage_lagrangian_le_of_discharge heUnder hEff hlam.1 he.1).2 h_lt hne)
      · by_cases h3 : g ≤ sigmaPlusO LInv dBar gamma rho
        · have he_np : eStar ≤ 0 := by
            simp only [eStar, optStorageControl_def, h2, h3, ↓reduceIte]; linarith
          exact ⟨gamma / rho, ⟨le_trans hPiMinus hEff, hPiPlus⟩,
            fun k ↦ by simp [dStar, optDeviceConsumption_def, h1, h2, h3],
            fun _ _ ↦ (storage_lagrangian_le_of_eq_discharge_rate hEff rfl he_np).2,
            h_nem (gamma / rho), fun hlo hhi _ _ _ ↦ Or.inr ⟨hz0, lt_of_lt_of_le hlo hEff, hhi⟩⟩
        · by_cases h4 : g ≤ sigmaMinusO LInv dBar gamma tau
          · have heStar : eStar = 0 := by simp [eStar, optStorageControl_def, h2, h3, h4]
            have h_mem : g ∈ Set.Icc (aggInvMarginalUtility LInv dBar (gamma / rho))
                (aggInvMarginalUtility LInv dBar (tau * gamma)) :=
              ⟨le_of_not_ge (sigmaPlusO_def LInv dBar gamma rho ▸ h3),
                sigmaMinusO_def LInv dBar gamma tau ▸ h4⟩
            rcases exists_lam_invMarginalUtility hAntiInv hCont hEff h_mem with ⟨lam, hlam, hd_eq⟩
            exact ⟨lam, ⟨le_trans hPiMinus hlam.1, le_trans hlam.2 hPiPlus⟩,
              fun k ↦ by simp [dStar, optDeviceConsumption_def, h1, h2, h3, h4, hd_eq k],
              fun _ _ ↦ heStar ▸ (storage_lagrangian_le_of_idle hlam.1 hlam.2).1, h_nem lam,
              fun hlo hhi _ _ _ ↦ Or.inr ⟨hz0, lt_of_lt_of_le hlo hlam.1,
                lt_of_le_of_lt hlam.2 hhi⟩⟩
          · by_cases h5 : g ≤ sigmaMinus LInv dBar gamma tau eOver
            · have he_nn : 0 ≤ eStar := by
                simp only [eStar, optStorageControl_def, h2, h3, h4, h5, ↓reduceIte]; linarith
              exact ⟨tau * gamma, ⟨hPiMinus, le_trans hEff hPiPlus⟩,
                fun k ↦ by simp [dStar, optDeviceConsumption_def, h1, h2, h3, h4, h5],
                fun _ _ ↦ (storage_lagrangian_le_of_eq_charge_rate hEff rfl he_nn).2,
                h_nem (tau * gamma), fun hlo hhi _ _ _ ↦ Or.inr ⟨hz0, hlo, lt_of_le_of_lt hEff hhi⟩⟩
            · have heStar : eStar = eOver := by simp [eStar, optStorageControl_def, h2, h3, h4, h5]
              have h_mem : g - eOver ∈ Set.Icc (aggInvMarginalUtility LInv dBar (tau * gamma))
                  (aggInvMarginalUtility LInv dBar piMinus) := by
                simp only [sigmaMinus_def, deltaMinus_def] at h5 h6
                exact ⟨by linarith, by linarith⟩
              rcases exists_lam_invMarginalUtility hAntiInv hCont hPiMinus h_mem with
                ⟨lam, hlam, hd_eq⟩
              refine ⟨lam, ⟨hlam.1, le_trans hlam.2 (le_trans hEff hPiPlus)⟩,
                fun k ↦ by simp [dStar, optDeviceConsumption_def, h1, h2, h3, h4, h5, h6, hd_eq k],
                fun e he ↦ heStar ▸ (storage_lagrangian_le_of_charge heOver hlam.2 hEff he.2).1,
                h_nem lam, fun _ _ e he hne ↦ ?_⟩
              rcases eq_or_lt_of_le hlam.2 with _ | h_lt
              · exact Or.inr ⟨hz0, by linarith, by linarith⟩
              · rw [heStar] at hne ⊢
                exact Or.inl ((storage_lagrangian_le_of_charge heOver hlam.2 hEff he.2).2 h_lt hne)
    · have h5 : ¬g ≤ sigmaMinus LInv dBar gamma tau eOver := fun h ↦ h6 (le_trans h hOrd5)
      have h4 : ¬g ≤ sigmaMinusO LInv dBar gamma tau := fun h ↦ h5 (le_trans h hOrd4)
      have h3 : ¬g ≤ sigmaPlusO LInv dBar gamma rho := fun h ↦ h4 (le_trans h hOrd3)
      have h2 : ¬g < sigmaPlus LInv dBar gamma rho eUnder :=
        fun h ↦ h3 (le_trans (le_of_lt h) hOrd2)
      have heStar : eStar = eOver := by simp [eStar, optStorageControl_def, h2, h3, h4, h5]
      have hz_np : zStar ≤ 0 := by
        rw [hzStar_eq, optNetConsumption_def]; simp only [h1, h6, ↓reduceIte]; linarith
      refine ⟨piMinus, ⟨le_rfl, le_trans hPiMinus (le_trans hEff hPiPlus)⟩,
        fun k ↦ by simp [dStar, optDeviceConsumption_def, h1, h2, h3, h4, h5, h6],
        fun e he ↦ heStar ▸ (storage_lagrangian_le_of_charge heOver hPiMinus hEff he.2).1,
        nemPayment_sub_piMinus_mul_eq_zero_of_nonpos piPlus piMinus hz_np,
        fun hlt _ e he hne ↦ Or.inl ?_⟩
      rw [heStar] at hne ⊢
      exact (storage_lagrangian_le_of_charge heOver hPiMinus hEff he.2).2 hlt hne

/-- For all $g \ge 0$, every $d \in \mathcal{D}$, and every $e \in [-\underline{e}, \overline{e}]$,
`(optDeviceConsumption, optStorageControl)` maximizes `stageCooptObjective`. -/
theorem thm_OptSD_maximizes_stageCooptObjective {dBar : Fin K → ℝ}
    (hdBar : ∀ k, 0 ≤ dBar k) (hDeriv : ∀ k, ∀ x ∈ Set.Icc 0 (dBar k), HasDerivAt (U k) (L k x) x)
    (hAnti : ∀ k, Antitone (L k)) (hRightInv : ∀ k, Function.RightInverse (LInv k) (L k))
    (hCont : ∀ k, Continuous (LInv k)) (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver)
    (hPiMinus : piMinus ≤ tau * gamma) (hEff : tau * gamma ≤ gamma / rho)
    (hPiPlus : gamma / rho ≤ piPlus) (hg : 0 ≤ g)
    {d : Fin K → ℝ} (hd : d ∈ consumptionSet dBar) {e : ℝ} (he : e ∈ Set.Icc (-eUnder) eOver) :
    stageCooptObjective U piPlus piMinus tau rho gamma d e g ≤
      stageCooptObjective U piPlus piMinus tau rho gamma
        (optDeviceConsumption LInv dBar piPlus piMinus tau rho gamma eUnder eOver g)
        (optStorageControl LInv dBar tau rho gamma eUnder eOver g) g := by
  rcases exists_shadow_price_optSD hAnti hRightInv hCont heUnder heOver hPiMinus hEff hPiPlus hg
    with ⟨lam, hlam_mem, hdStar_eq, heStar_le, h_nem_star, _⟩
  set dStar := optDeviceConsumption LInv dBar piPlus piMinus tau rho gamma eUnder eOver g
  set eStar := optStorageControl LInv dBar tau rho gamma eUnder eOver g
  rw [stageCooptObjective_lagrangian_decomp U piPlus piMinus tau rho gamma lam d e g,
    stageCooptObjective_lagrangian_decomp U piPlus piMinus tau rho gamma lam dStar eStar g,
    h_nem_star]
  have h_sum_le : (∑ k, (U k (d k) - lam * d k)) ≤ ∑ k, (U k (dStar k) - lam * dStar k) :=
    Finset.sum_le_sum fun k _ ↦ hdStar_eq k ▸ device_utility_sub_linear_le_invMarginalUtility
      (hdBar k) (hDeriv k) (hAnti k) (hRightInv k) lam (mem_consumptionSet_iff.mp hd k)
  linarith [heStar_le e he, lam_mul_le_nemPayment hlam_mem.1 hlam_mem.2 (netConsumption d e g)]

/-- Under strictly antitone marginal utilities (`StrictAnti (L k)`) and strict sandwiched salvage
inequalities $\pi^- < \tau \gamma \le \gamma / \rho < \pi^+$, `(optDeviceConsumption,
optStorageControl)` is the unique maximizer of `stageCooptObjective` for $g \ge 0$. -/
theorem thm_OptSD_unique_maximizer {dBar : Fin K → ℝ}
    (hdBar : ∀ k, 0 ≤ dBar k) (hDeriv : ∀ k, ∀ x ∈ Set.Icc 0 (dBar k), HasDerivAt (U k) (L k x) x)
    (hStrictAnti : ∀ k, StrictAnti (L k)) (hRightInv : ∀ k, Function.RightInverse (LInv k) (L k))
    (hCont : ∀ k, Continuous (LInv k)) (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver)
    (hPiMinus : piMinus < tau * gamma) (hEff : tau * gamma ≤ gamma / rho)
    (hPiPlus : gamma / rho < piPlus) (hg : 0 ≤ g)
    {d : Fin K → ℝ} (hd : d ∈ consumptionSet dBar) {e : ℝ} (he : e ∈ Set.Icc (-eUnder) eOver)
    (hMax : stageCooptObjective U piPlus piMinus tau rho gamma
        (optDeviceConsumption LInv dBar piPlus piMinus tau rho gamma eUnder eOver g)
        (optStorageControl LInv dBar tau rho gamma eUnder eOver g) g ≤
      stageCooptObjective U piPlus piMinus tau rho gamma d e g) :
    d = optDeviceConsumption LInv dBar piPlus piMinus tau rho gamma eUnder eOver g ∧
      e = optStorageControl LInv dBar tau rho gamma eUnder eOver g := by
  have hAnti : ∀ k, Antitone (L k) := fun k ↦ (hStrictAnti k).antitone
  rcases exists_shadow_price_optSD hAnti hRightInv hCont heUnder heOver (le_of_lt hPiMinus) hEff
      (le_of_lt hPiPlus) hg with ⟨lam, hlam_mem, hdStar_eq, heStar_le, h_nem_star, h_strict_e⟩
  set dStar := optDeviceConsumption LInv dBar piPlus piMinus tau rho gamma eUnder eOver g
  set eStar := optStorageControl LInv dBar tau rho gamma eUnder eOver g
  have h_decomp_d := stageCooptObjective_lagrangian_decomp U piPlus piMinus tau rho gamma lam d e g
  have h_decomp_star :=
    stageCooptObjective_lagrangian_decomp U piPlus piMinus tau rho gamma lam dStar eStar g
  have h_stor_le := heStar_le e he
  have h_nem := lam_mul_le_nemPayment hlam_mem.1 hlam_mem.2 (netConsumption d e g)
  have hd_eq : d = dStar := by
    by_contra hne; obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hne
    have h_sum_lt : (∑ k, (U k (d k) - lam * d k)) < ∑ k, (U k (dStar k) - lam * dStar k) :=
      Finset.sum_lt_sum
        (fun k _ ↦ hdStar_eq k ▸ device_utility_sub_linear_le_invMarginalUtility (hdBar k)
          (hDeriv k) (hAnti k) (hRightInv k) lam (mem_consumptionSet_iff.mp hd k))
        ⟨k₀, Finset.mem_univ k₀, hdStar_eq k₀ ▸ device_utility_sub_linear_lt_invMarginalUtility
          (hdBar k₀) (hDeriv k₀) (hStrictAnti k₀) (hRightInv k₀) lam
          (mem_consumptionSet_iff.mp hd k₀) (by rwa [← hdStar_eq k₀])⟩
    linarith
  refine ⟨hd_eq, ?_⟩
  by_contra he_ne; subst hd_eq
  rcases h_strict_e hPiMinus hPiPlus e he he_ne with h_stor_lt | ⟨hzStar_zero, hlam_lo, hlam_hi⟩
  · linarith
  · have hz_ne : netConsumption dStar e g ≠ 0 := fun hz_eq ↦ he_ne (by
      simp only [netConsumption_def] at hzStar_zero hz_eq; linarith)
    linarith [nemPayment_sub_lam_mul_pos_of_ne_zero hlam_lo hlam_hi hz_ne]

/-! ### Monotonicity in Renewable Generation and Salvage Comparative Statics -/

/-- The optimal net consumption $z^\ast(g)$ is antitone in the renewable generation $g$. -/
theorem thm_OptNetD_antitone_netConsumption (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus eUnder eOver : ℝ) :
    Antitone (optNetConsumption LInv dBar piPlus piMinus eUnder eOver) := by
  intro _ _ _; simp only [optNetConsumption_def]; split_ifs <;> linarith

/-- Under $\tau \gamma \le \gamma / \rho$ and $\underline{e}, \overline{e} \ge 0$, $e^\ast(g)$ is
monotonically non-decreasing in $g$. -/
theorem thm_OptNetD_monotone_storageControl (dBar : Fin K → ℝ) (hAnti : ∀ k, Antitone (LInv k))
    (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver) (hEff : tau * gamma ≤ gamma / rho) :
    Monotone (optStorageControl LInv dBar tau rho gamma eUnder eOver) := by
  intro g₁ g₂ hg
  have hRho_le_tau := antitone_aggInvMarginalUtility dBar hAnti hEff
  have hPos := aggInvMarginalUtility_nonneg LInv dBar (gamma / rho)
  rw [optStorageControl_def LInv dBar tau rho gamma eUnder eOver g₁,
    optStorageControl_def LInv dBar tau rho gamma eUnder eOver g₂]
  simp only [sigmaPlus_def, sigmaPlusO_def, sigmaMinusO_def, sigmaMinus_def, max_def]
  split_ifs <;> linarith

/-- On $[0, \infty)$, $d^\ast(g)$ is monotonically non-decreasing in $g$. -/
theorem thm_OptNetD_monotone_totalConsumption (dBar : Fin K → ℝ) (hAnti : ∀ k, Antitone (LInv k))
    (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver) (hPiMinus : piMinus ≤ tau * gamma)
    (hEff : tau * gamma ≤ gamma / rho) (hPiPlus : gamma / rho ≤ piPlus) :
    MonotoneOn
      (optTotalConsumption LInv dBar piPlus piMinus tau rho gamma eUnder eOver) (Set.Ici 0) := by
  intro g₁ hg₁ g₂ hg₂ hg
  rw [optTotalConsumption_eq_storageAugmented dBar hAnti heUnder heOver hPiMinus hEff hPiPlus hg₁,
    optTotalConsumption_eq_storageAugmented dBar hAnti heUnder heOver hPiMinus hEff hPiPlus hg₂]
  refine max_le_max le_rfl (min_le_min le_rfl ?_)
  have hRho_le_tau := antitone_aggInvMarginalUtility dBar hAnti hEff
  rw [optStorageControl_def LInv dBar tau rho gamma eUnder eOver g₁,
    optStorageControl_def LInv dBar tau rho gamma eUnder eOver g₂]
  simp only [sigmaPlus_def, sigmaPlusO_def, sigmaMinusO_def, sigmaMinus_def, max_def]
  simp only [Set.mem_Ici] at hg₁; split_ifs <;> linarith

/-- For each device $k$, $d_k^\ast(g)$ is monotonically non-decreasing in $g$. -/
theorem thm_OptSD_monotone_deviceConsumption (dBar : Fin K → ℝ)
    (hAnti : ∀ k, Antitone (LInv k)) (hCont : ∀ k, Continuous (LInv k))
    (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver) (hPiMinus : piMinus ≤ tau * gamma)
    (hEff : tau * gamma ≤ gamma / rho) (hPiPlus : gamma / rho ≤ piPlus) (k : Fin K) :
    Monotone (fun g ↦ optDeviceConsumption LInv dBar piPlus piMinus tau rho gamma eUnder eOver g
      k) := by
  intro g₁ g₂ hg; dsimp only
  have hdp_nonneg : 0 ≤ deltaPlus LInv dBar piPlus eUnder := le_max_right _ _
  have hPi_le : piMinus ≤ piPlus := le_trans hPiMinus (le_trans hEff hPiPlus)
  rcases lt_or_ge g₂ 0 with hg₂_neg | hg₂_nonneg
  · have hc2 : g₂ < deltaPlus LInv dBar piPlus eUnder := lt_of_lt_of_le hg₂_neg hdp_nonneg
    simp [optDeviceConsumption_def, lt_of_le_of_lt hg hc2, hc2]
  · obtain ⟨hEq2, hMem2⟩ := optDeviceConsumption_eq_comp_optTotalConsumption dBar hAnti heUnder
      heOver hPiMinus hEff hPiPlus hg₂_nonneg
    rcases lt_or_ge g₁ 0 with hg₁_neg | hg₁_nonneg
    · have hc1 : g₁ < deltaPlus LInv dBar piPlus eUnder := lt_of_lt_of_le hg₁_neg hdp_nonneg
      rw [show optDeviceConsumption LInv dBar piPlus piMinus tau rho gamma eUnder eOver g₁ k =
          invMarginalUtility LInv dBar k
            (aggInvMarginalUtilityInv LInv dBar (aggInvMarginalUtility LInv dBar piPlus)) by
        simp only [optDeviceConsumption_def, hc1, ↓reduceIte]
        exact (invMarginalUtility_aggInvMarginalUtilityInv_aggInvMarginalUtility hAnti piPlus
          k).symm, hEq2 k]
      exact monotoneOn_invMarginalUtility_comp_aggInvMarginalUtilityInv hAnti hCont hPi_le
        ⟨le_rfl, antitone_aggInvMarginalUtility dBar hAnti hPi_le⟩ hMem2 hMem2.1 k
    · obtain ⟨hEq1, hMem1⟩ := optDeviceConsumption_eq_comp_optTotalConsumption dBar hAnti heUnder
        heOver hPiMinus hEff hPiPlus hg₁_nonneg
      rw [hEq1 k, hEq2 k]
      exact monotoneOn_invMarginalUtility_comp_aggInvMarginalUtilityInv hAnti hCont hPi_le hMem1
        hMem2 (thm_OptNetD_monotone_totalConsumption dBar hAnti heUnder heOver hPiMinus hEff
          hPiPlus hg₁_nonneg hg₂_nonneg hg) k

/-- For $\tau, \rho > 0$ and $\underline{e}, \overline{e} \ge 0$, `optStorageControl` is
monotonically non-decreasing in $\gamma$. -/
theorem monotone_optStorageControl_gamma (dBar : Fin K → ℝ) (hAnti : ∀ k, Antitone (LInv k))
    (htau : 0 < tau) (hrho : 0 < rho) (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver) (g : ℝ) :
    Monotone (fun gamma ↦ optStorageControl LInv dBar tau rho gamma eUnder eOver g) := by
  intro γ₁ γ₂ hγ; dsimp only
  have hsP := antitone_sigmaPlus_gamma dBar eUnder hAnti hrho hγ
  have hsPO := antitone_sigmaPlusO_gamma dBar hAnti hrho hγ
  have hsMO := antitone_sigmaMinusO_gamma dBar hAnti htau hγ
  have hsM := antitone_sigmaMinus_gamma dBar eOver hAnti htau hγ
  have hPos := aggInvMarginalUtility_nonneg LInv dBar (γ₂ / rho)
  rw [optStorageControl_def LInv dBar tau rho γ₁ eUnder eOver g,
    optStorageControl_def LInv dBar tau rho γ₂ eUnder eOver g]
  simp only [sigmaPlus_def, sigmaPlusO_def, sigmaMinus_def, ← sigmaMinusO_def, max_def] at *
  split_ifs <;> linarith

/-- For $\gamma \ge 0$ and $\overline{e} \ge 0$, `optStorageControl` is monotonically
non-decreasing in the charging efficiency $\tau$. -/
theorem monotone_optStorageControl_tau (dBar : Fin K → ℝ) (hAnti : ∀ k, Antitone (LInv k))
    (hgamma : 0 ≤ gamma) (heOver : 0 ≤ eOver) (rho eUnder g : ℝ) :
    Monotone (fun tau ↦ optStorageControl LInv dBar tau rho gamma eUnder eOver g) := by
  intro τ₁ τ₂ hτ; dsimp only
  have hsMO := antitone_sigmaMinusO_tau dBar hAnti hgamma hτ
  have hsM := antitone_sigmaMinus_tau dBar eOver hAnti hgamma hτ
  rw [optStorageControl_def LInv dBar τ₁ rho gamma eUnder eOver g,
    optStorageControl_def LInv dBar τ₂ rho gamma eUnder eOver g]
  simp only [sigmaMinus_def, ← sigmaMinusO_def] at *
  split_ifs <;> linarith

/-- For $\gamma \ge 0$ and $\underline{e}, \overline{e} \ge 0$, `optStorageControl` is
antitone in the discharging efficiency $\rho > 0$ (higher $\rho$ reduces discharging losses,
yielding lower $e^\ast$). -/
theorem antitoneOn_optStorageControl_rho (dBar : Fin K → ℝ) (hAnti : ∀ k, Antitone (LInv k))
    (hgamma : 0 ≤ gamma) (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver) (tau g : ℝ) :
    AntitoneOn (fun rho ↦ optStorageControl LInv dBar tau rho gamma eUnder eOver g)
      (Set.Ioi 0) := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ hρ; dsimp only
  have hsP := monotoneOn_sigmaPlus_rho dBar eUnder hAnti hgamma hρ₁ hρ₂ hρ
  have hsPO := monotoneOn_sigmaPlusO_rho dBar hAnti hgamma hρ₁ hρ₂ hρ
  have hPos₁ := aggInvMarginalUtility_nonneg LInv dBar (gamma / ρ₁)
  rw [optStorageControl_def LInv dBar tau ρ₁ gamma eUnder eOver g,
    optStorageControl_def LInv dBar tau ρ₂ gamma eUnder eOver g]
  simp only [sigmaPlus_def, sigmaPlusO_def, max_def] at *
  split_ifs <;> linarith

/-- Tariff invariance of optimal storage control under two NEM X tariff pairs satisfying strict
sandwiched salvage bounds at $g \ge 0$. -/
theorem thm_OptSD_storageControl_tariff_invariant {dBar : Fin K → ℝ}
    {piPlus₁ piMinus₁ piPlus₂ piMinus₂ : ℝ} (hdBar : ∀ k, 0 ≤ dBar k)
    (hDeriv : ∀ k, ∀ x ∈ Set.Icc 0 (dBar k), HasDerivAt (U k) (L k x) x)
    (hStrictAnti : ∀ k, StrictAnti (L k)) (hRightInv : ∀ k, Function.RightInverse (LInv k) (L k))
    (hCont : ∀ k, Continuous (LInv k)) (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver)
    (hEff : tau * gamma ≤ gamma / rho)
    (hPiMinus₁ : piMinus₁ < tau * gamma) (hPiPlus₁ : gamma / rho < piPlus₁)
    (hPiMinus₂ : piMinus₂ < tau * gamma) (hPiPlus₂ : gamma / rho < piPlus₂) (hg : 0 ≤ g)
    {d₁ d₂ : Fin K → ℝ} (hd₁ : d₁ ∈ consumptionSet dBar) (hd₂ : d₂ ∈ consumptionSet dBar)
    {e₁ e₂ : ℝ} (he₁ : e₁ ∈ Set.Icc (-eUnder) eOver) (he₂ : e₂ ∈ Set.Icc (-eUnder) eOver)
    (hMax₁ : ∀ d ∈ consumptionSet dBar, ∀ e ∈ Set.Icc (-eUnder) eOver,
      stageCooptObjective U piPlus₁ piMinus₁ tau rho gamma d e g ≤
        stageCooptObjective U piPlus₁ piMinus₁ tau rho gamma d₁ e₁ g)
    (hMax₂ : ∀ d ∈ consumptionSet dBar, ∀ e ∈ Set.Icc (-eUnder) eOver,
      stageCooptObjective U piPlus₂ piMinus₂ tau rho gamma d e g ≤
        stageCooptObjective U piPlus₂ piMinus₂ tau rho gamma d₂ e₂ g) :
    e₁ = optStorageControl LInv dBar tau rho gamma eUnder eOver g ∧ e₁ = e₂ := by
  have he₁_eq := (thm_OptSD_unique_maximizer hdBar hDeriv hStrictAnti hRightInv hCont heUnder
    heOver hPiMinus₁ hEff hPiPlus₁ hg hd₁ he₁
    (hMax₁ _ (optDeviceConsumption_mem_consumptionSet LInv hdBar _ _ _ _ _ _ _ g)
      _ (optStorageControl_mem_Icc LInv dBar _ _ _ heUnder heOver g))).2
  have he₂_eq := (thm_OptSD_unique_maximizer hdBar hDeriv hStrictAnti hRightInv hCont heUnder
    heOver hPiMinus₂ hEff hPiPlus₂ hg hd₂ he₂
    (hMax₂ _ (optDeviceConsumption_mem_consumptionSet LInv hdBar _ _ _ _ _ _ _ g)
      _ (optStorageControl_mem_Icc LInv dBar _ _ _ heUnder heOver g))).2
  exact ⟨he₁_eq, he₁_eq.trans he₂_eq.symm⟩

/-! ### Measurability and Multi-Stage Bellman MDP Optimality -/

/-- The optimal net consumption function $g \mapsto z^\ast(g)$ is Borel measurable. -/
theorem measurable_optNetConsumption (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus eUnder eOver : ℝ) :
    Measurable (optNetConsumption LInv dBar piPlus piMinus eUnder eOver) :=
  (thm_OptNetD_antitone_netConsumption LInv dBar piPlus piMinus eUnder eOver).measurable

/-- The optimal storage control function $g \mapsto e^\ast(g)$ is Borel measurable. -/
theorem measurable_optStorageControl (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (tau rho gamma eUnder eOver : ℝ) :
    Measurable (optStorageControl LInv dBar tau rho gamma eUnder eOver) := by
  unfold optStorageControl
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Iic (measurable_id.sub measurable_const)
      (Measurable.ite measurableSet_Iic measurable_const
        (Measurable.ite measurableSet_Iic (measurable_id.sub measurable_const) measurable_const)))

/-- Under $\pi^- \le \tau \gamma \le \gamma / \rho \le \pi^+$ and $\underline{e}, \overline{e} \ge
0$, each device schedule $g \mapsto d_k^\ast(g)$ is Borel measurable. -/
theorem measurable_optDeviceConsumption_apply (dBar : Fin K → ℝ)
    (hAnti : ∀ k, Antitone (LInv k)) (hCont : ∀ k, Continuous (LInv k))
    (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver) (hPiMinus : piMinus ≤ tau * gamma)
    (hEff : tau * gamma ≤ gamma / rho) (hPiPlus : gamma / rho ≤ piPlus) (k : Fin K) :
    Measurable (fun g ↦ optDeviceConsumption LInv dBar piPlus piMinus tau rho gamma eUnder eOver g
      k) :=
  (thm_OptSD_monotone_deviceConsumption dBar hAnti hCont heUnder heOver hPiMinus hEff
    hPiPlus k).measurable

/-- Under $\pi^- \le \tau \gamma \le \gamma / \rho \le \pi^+$ and $\underline{e}, \overline{e} \ge
0$, the vector-valued device policy $g \mapsto d^\ast(g)$ is Borel measurable. -/
theorem measurable_optDeviceConsumption (dBar : Fin K → ℝ)
    (hAnti : ∀ k, Antitone (LInv k)) (hCont : ∀ k, Continuous (LInv k))
    (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver) (hPiMinus : piMinus ≤ tau * gamma)
    (hEff : tau * gamma ≤ gamma / rho) (hPiPlus : gamma / rho ≤ piPlus) :
    Measurable (optDeviceConsumption LInv dBar piPlus piMinus tau rho gamma eUnder eOver) :=
  measurable_pi_iff.mpr fun k ↦
    measurable_optDeviceConsumption_apply dBar hAnti hCont heUnder heOver hPiMinus hEff hPiPlus k

end SingleStage

/-- Multi-stage closed-form threshold policy $\mu_t^\ast(g_t) = (d_t^\ast(g_t), e_t^\ast(g_t))$. -/
noncomputable def optCooptPolicy {T K : ℕ} (LInv : Fin T → Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus : Fin T → ℝ) (tau rho gamma eUnder eOver : ℝ)
    (t : Fin T) (g : ℝ) : (Fin K → ℝ) × ℝ :=
  (optDeviceConsumption (LInv t) dBar (piPlus t) (piMinus t) tau rho gamma eUnder eOver g,
    optStorageControl (LInv t) dBar tau rho gamma eUnder eOver g)

theorem optCooptPolicy_def {T K : ℕ} (LInv : Fin T → Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus : Fin T → ℝ) (tau rho gamma eUnder eOver : ℝ) (t : Fin T) (g : ℝ) :
    optCooptPolicy LInv dBar piPlus piMinus tau rho gamma eUnder eOver t g =
      (optDeviceConsumption (LInv t) dBar (piPlus t) (piMinus t) tau rho gamma eUnder eOver g,
        optStorageControl (LInv t) dBar tau rho gamma eUnder eOver g) := by rfl

/-- Stagewise feasibility of `optCooptPolicy` in `nslActionSet`. -/
theorem optCooptPolicy_mem_nslActionSet {T K : ℕ} (LInv : Fin T → Fin K → ℝ → ℝ)
    {dBar : Fin K → ℝ} (hdBar : ∀ k, 0 ≤ dBar k) (piPlus piMinus : Fin T → ℝ) (tau rho gamma : ℝ)
    {eUnder eOver : ℝ} (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver) (t : Fin T) (g : ℝ) :
    optCooptPolicy LInv dBar piPlus piMinus tau rho gamma eUnder eOver t g ∈
      nslActionSet dBar eUnder eOver :=
  mem_nslActionSet_iff.mpr
    ⟨optDeviceConsumption_mem_consumptionSet (LInv t) hdBar (piPlus t) (piMinus t) tau rho gamma
        eUnder eOver g,
      optStorageControl_mem_Icc (LInv t) dBar tau rho gamma heUnder heOver g⟩

/-- Stagewise Borel measurability of `optCooptPolicy`. -/
theorem measurable_optCooptPolicy {T K : ℕ} {LInv : Fin T → Fin K → ℝ → ℝ} (dBar : Fin K → ℝ)
    {piPlus piMinus : Fin T → ℝ} {tau rho gamma eUnder eOver : ℝ}
    (htau0 : 0 < tau) (htau1 : tau ≤ 1) (hrho0 : 0 < rho) (hrho1 : rho ≤ 1)
    (hgamma : 0 ≤ gamma) (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver)
    (hAnti : ∀ t k, Antitone (LInv t k)) (hCont : ∀ t k, Continuous (LInv t k))
    (hSalvage : ∀ t, SandwichedSalvage (piPlus t) (piMinus t) tau rho gamma) (t : Fin T) :
    Measurable (optCooptPolicy LInv dBar piPlus piMinus tau rho gamma eUnder eOver t) := by
  obtain ⟨hPiMinus, hPiPlus⟩ := (sandwichedSalvage_iff htau0 hrho0).mp (hSalvage t)
  have hEff := tau_mul_gamma_le_gamma_div_rho htau0 htau1 hrho0 hrho1 hgamma
  exact (measurable_optDeviceConsumption dBar (hAnti t) (hCont t) heUnder heOver hPiMinus hEff
    hPiPlus).prodMk (measurable_optStorageControl (LInv t) dBar tau rho gamma eUnder eOver)

section MultiStageBellmanOptimality

variable {T K : ℕ} {U L LInv : Fin T → Fin K → ℝ → ℝ} {dBar : Fin K → ℝ}
  {piPlus piMinus : Fin T → ℝ} {tau rho gamma eUnder eOver s0 : ℝ}
  {κ : Fin T → Kernel ℝ ℝ} [∀ t, IsMarkovKernel (κ t)]
  (hMom : HasLinearFirstMoment κ) (hNonnegSupp : ∀ t g, (κ t g) (Set.Iio 0) = 0)
  (hdBar : ∀ k, 0 ≤ dBar k) (htau0 : 0 < tau) (htau1 : tau ≤ 1) (hrho0 : 0 < rho)
  (hrho1 : rho ≤ 1) (hgamma : 0 ≤ gamma) (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver)
  (hDeriv : ∀ t k, ∀ x ∈ Set.Icc 0 (dBar k), HasDerivAt (U t k) (L t k x) x)
  (hAnti : ∀ t k, Antitone (L t k))
  (hRightInv : ∀ t k, Function.RightInverse (LInv t k) (L t k))
  (hCont : ∀ t k, Continuous (LInv t k))
  (hSalvage : ∀ t, SandwichedSalvage (piPlus t) (piMinus t) tau rho gamma)

include hMom hNonnegSupp hdBar htau0 htau1 hrho0 hrho1 hgamma heUnder heOver hDeriv hAnti
  hRightInv hCont hSalvage in
/-- Multi-stage Bellman optimality: `policyValue` under `optCooptPolicy` attains `bellmanValue` for
all $g \ge 0$. -/
theorem thm_OptSD_policyValue_eq_bellmanValue (t : Fin (T + 1)) (s : ℝ) {g : ℝ} (hg : 0 ≤ g) :
    policyValue U piPlus piMinus tau rho gamma s0 κ
        (fun i _ g' ↦ optCooptPolicy LInv dBar piPlus piMinus tau rho gamma eUnder eOver i g')
        t s g =
      bellmanValue U dBar piPlus piMinus tau rho gamma eUnder eOver s0 κ t s g := by
  have hU_cont : ∀ i k, ContinuousOn (U i k) (Set.Icc 0 (dBar k)) :=
    fun i k x hx ↦ (hDeriv i k x hx).continuousAt.continuousWithinAt
  have hEff := tau_mul_gamma_le_gamma_div_rho htau0 htau1 hrho0 hrho1 hgamma
  refine policyValue_eq_bellmanValue_of_maximizer_nonneg hMom hdBar heUnder heOver hU_cont
    hNonnegSupp
    (fun i g' _ ↦ optCooptPolicy_mem_nslActionSet LInv hdBar piPlus piMinus tau rho gamma
      heUnder heOver i g')
    (fun i g' hg' u hu ↦ ?_) t s hg
  obtain ⟨hd_u, he_u⟩ := mem_nslActionSet_iff.mp hu
  obtain ⟨hPiMinus, hPiPlus⟩ := (sandwichedSalvage_iff htau0 hrho0).mp (hSalvage i)
  exact thm_OptSD_maximizes_stageCooptObjective hdBar (hDeriv i) (hAnti i) (hRightInv i) (hCont i)
    heUnder heOver hPiMinus hEff hPiPlus hg' hd_u he_u

include hMom hNonnegSupp hdBar htau0 htau1 hrho0 hrho1 hgamma heUnder heOver hDeriv hAnti
  hRightInv hCont hSalvage in
/-- Multi-stage Bellman optimality of `optCooptPolicy` for `socConstrainedBellmanValue` on the
remaining-stage NSL state-of-charge tube and $g \ge 0$. -/
theorem thm_OptSD_policyValue_eq_socConstrainedBellmanValue {B : ℝ} (t : Fin (T + 1)) {s g : ℝ}
    (hs_lo : ((T : ℝ) - (t.val : ℝ)) * eUnder / rho ≤ s)
    (hs_hi : s ≤ B - ((T : ℝ) - (t.val : ℝ)) * tau * eOver) (hg : 0 ≤ g) :
    policyValue U piPlus piMinus tau rho gamma s0 κ
        (fun i _ g' ↦ optCooptPolicy LInv dBar piPlus piMinus tau rho gamma eUnder eOver i g')
        t s g =
      socConstrainedBellmanValue U dBar piPlus piMinus tau rho gamma B eUnder eOver s0 κ t s g := by
  rw [socConstrainedBellmanValue_eq_bellmanValue_of_nsl U dBar piPlus piMinus gamma B s0 κ
    htau0 hrho0 heUnder heOver t hs_lo hs_hi g]
  exact thm_OptSD_policyValue_eq_bellmanValue hMom hNonnegSupp hdBar htau0 htau1 hrho0 hrho1
    hgamma heUnder heOver hDeriv hAnti hRightInv hCont hSalvage t s hg

include hMom hNonnegSupp hdBar htau0 htau1 hrho0 hrho1 hgamma heUnder heOver hDeriv hAnti
  hRightInv hCont hSalvage in
/-- Global multi-stage MDP policy optimality: `optCooptPolicy` maximizes `policyValue` over all
stagewise-feasible Borel-measurable state-dependent policies $\mu$ for $g \ge 0$. -/
theorem thm_OptSD_optimal_mdp_policy {μ : Fin T → ℝ → ℝ → (Fin K → ℝ) × ℝ}
    (hFeas : ∀ i s' g', μ i s' g' ∈ nslActionSet dBar eUnder eOver)
    (hMeas : ∀ i, Measurable (Function.uncurry (μ i)))
    (t : Fin (T + 1)) (s : ℝ) {g : ℝ} (hg : 0 ≤ g) :
    policyValue U piPlus piMinus tau rho gamma s0 κ μ t s g ≤
      policyValue U piPlus piMinus tau rho gamma s0 κ
        (fun i _ g' ↦ optCooptPolicy LInv dBar piPlus piMinus tau rho gamma eUnder eOver i g')
        t s g := by
  have hU_cont : ∀ i k, ContinuousOn (U i k) (Set.Icc 0 (dBar k)) :=
    fun i k x hx ↦ (hDeriv i k x hx).continuousAt.continuousWithinAt
  rw [thm_OptSD_policyValue_eq_bellmanValue hMom hNonnegSupp hdBar htau0 htau1 hrho0 hrho1 hgamma
    heUnder heOver hDeriv hAnti hRightInv hCont hSalvage t s hg]
  exact policyValue_le_bellmanValue_of_measurable hMom hdBar heUnder heOver hU_cont hFeas hMeas
    t s g

end MultiStageBellmanOptimality

/-! ### Storage-Consumption Complementarity, Storage Given Consumption, and Passive Prosumers -/

section StructuralAndPassive

variable {K : ℕ} {LInv : Fin K → ℝ → ℝ} {piPlus piMinus tau rho gamma eUnder eOver : ℝ}

/-- Complementarity between optimal storage operation and net consumption: $e^\ast(g) z^\ast(g) \le
0$. -/
theorem prop_complementarity_netConsumption (dBar : Fin K → ℝ) (hAnti : ∀ k, Antitone (LInv k))
    (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver) (hPiMinus : piMinus ≤ tau * gamma)
    (hEff : tau * gamma ≤ gamma / rho) (hPiPlus : gamma / rho ≤ piPlus) (g : ℝ) :
    optStorageControl LInv dBar tau rho gamma eUnder eOver g *
        optNetConsumption LInv dBar piPlus piMinus eUnder eOver g ≤ 0 := by
  obtain ⟨hOrd1, hOrd2, hOrd3, hOrd4, hOrd5⟩ :=
    thm_OptSD_threshold_order dBar hAnti heUnder heOver hPiMinus hEff hPiPlus
  simp only [optNetConsumption_def, optStorageControl_def]
  split_ifs <;> nlinarith

/-- Complementarity between optimal storage operation and DG-adjusted consumption:
$e^\ast(g) (d^\ast(g) - g) \le 0$. -/
theorem prop_complementarity_dgAdjustedConsumption (dBar : Fin K → ℝ)
    (hAnti : ∀ k, Antitone (LInv k)) (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver)
    (hPiMinus : piMinus ≤ tau * gamma) (hEff : tau * gamma ≤ gamma / rho)
    (hPiPlus : gamma / rho ≤ piPlus) (g : ℝ) :
    optStorageControl LInv dBar tau rho gamma eUnder eOver g *
        (optTotalConsumption LInv dBar piPlus piMinus tau rho gamma eUnder eOver g - g) ≤ 0 := by
  set eStar := optStorageControl LInv dBar tau rho gamma eUnder eOver g
  set zStar := optNetConsumption LInv dBar piPlus piMinus eUnder eOver g
  have h_id : eStar * (optTotalConsumption LInv dBar piPlus piMinus tau rho gamma eUnder eOver g -
      g) = eStar * zStar - eStar * eStar := by
    simp only [optTotalConsumption_def, eStar, zStar]; ring
  linarith [prop_complementarity_netConsumption dBar hAnti heUnder heOver hPiMinus hEff hPiPlus g,
    mul_self_nonneg eStar]

/-- Perturbation characterization of complementarity: if $e \in [-\underline{e}, \overline{e}]$
maximizes `stageCooptObjective` at fixed $d$ under $\pi^- < \gamma / \rho$ and $\tau \gamma <
\pi^+$, then $e \cdot z \le 0$ and $e \cdot \tilde{d} \le 0$. -/
theorem prop_complementarity_of_maximizer (U : Fin K → ℝ → ℝ) {g : ℝ} {d : Fin K → ℝ} {e : ℝ}
    (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver) (he : e ∈ Set.Icc (-eUnder) eOver)
    (hPiMinus : piMinus < gamma / rho) (hPiPlus : tau * gamma < piPlus)
    (hMax : ∀ e' ∈ Set.Icc (-eUnder) eOver,
      stageCooptObjective U piPlus piMinus tau rho gamma d e' g ≤
        stageCooptObjective U piPlus piMinus tau rho gamma d e g) :
    e * netConsumption d e g ≤ 0 ∧ e * dgAdjustedConsumption d g ≤ 0 := by
  set z := netConsumption d e g
  have h_part_a : e * z ≤ 0 := by
    by_contra! h_pos
    rcases lt_trichotomy e 0 with he_neg | rfl | he_pos
    · have hz_neg : z < 0 := by nlinarith
      set eps := min (-e) (-z)
      have heps_pos : 0 < eps := lt_min (neg_pos.mpr he_neg) (neg_pos.mpr hz_neg)
      have he'_np : e + eps ≤ 0 := by linarith [min_le_left (-e) (-z)]
      have hz'_eq : netConsumption d (e + eps) g = z + eps := by simp [z, netConsumption_def]; ring
      have hz'_np : netConsumption d (e + eps) g ≤ 0 := by linarith [min_le_right (-e) (-z)]
      have h_diff : stageCooptObjective U piPlus piMinus tau rho gamma d (e + eps) g -
          stageCooptObjective U piPlus piMinus tau rho gamma d e g =
          (gamma / rho - piMinus) * eps := by
        rw [stageCooptObjective_def, stageCooptObjective_def, prosumerSurplus_def,
          prosumerSurplus_def, nemPayment_of_nonpos piPlus piMinus 0 hz'_np,
          nemPayment_of_nonpos piPlus piMinus 0 (le_of_lt hz_neg), hz'_eq,
          socDelta_of_nonpos tau rho he'_np, socDelta_of_nonpos tau rho (le_of_lt he_neg)]; ring
      linarith [hMax (e + eps) ⟨by linarith [he.1], le_trans he'_np heOver⟩,
        mul_pos (sub_pos.mpr hPiMinus) heps_pos]
    · simp at h_pos
    · have hz_pos : 0 < z := by nlinarith
      set eps := min e z
      have heps_pos : 0 < eps := lt_min he_pos hz_pos
      have he'_nn : 0 ≤ e - eps := by linarith [min_le_left e z]
      have hz'_eq : netConsumption d (e - eps) g = z - eps := by simp [z, netConsumption_def]; ring
      have hz'_nn : 0 ≤ netConsumption d (e - eps) g := by linarith [min_le_right e z]
      have h_diff : stageCooptObjective U piPlus piMinus tau rho gamma d (e - eps) g -
          stageCooptObjective U piPlus piMinus tau rho gamma d e g =
          (piPlus - tau * gamma) * eps := by
        rw [stageCooptObjective_def, stageCooptObjective_def, prosumerSurplus_def,
          prosumerSurplus_def, nemPayment_of_nonneg piPlus piMinus 0 hz'_nn,
          nemPayment_of_nonneg piPlus piMinus 0 (le_of_lt hz_pos), hz'_eq,
          socDelta_of_nonneg tau rho he'_nn, socDelta_of_nonneg tau rho (le_of_lt he_pos)]; ring
      linarith [hMax (e - eps) ⟨le_trans (neg_nonpos.mpr heUnder) he'_nn, by linarith [he.2]⟩,
        mul_pos (sub_pos.mpr hPiPlus) heps_pos]
  have h_id : e * dgAdjustedConsumption d g = e * z - e * e := by
    simp only [z, netConsumption_def, dgAdjustedConsumption_def]; ring
  exact ⟨h_part_a, by nlinarith⟩

/-- At $d^\ast(g)$, $e^\ast(g) = \max(g - d^\ast(g), -\underline{e})$ when $g \le d^\ast(g)$ and
$e^\ast(g) = \min(g - d^\ast(g), \overline{e})$ when $g > d^\ast(g)$. -/
theorem prop_OptS_eq (dBar : Fin K → ℝ) (hAnti : ∀ k, Antitone (LInv k))
    (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver) (hPiMinus : piMinus ≤ tau * gamma)
    (hEff : tau * gamma ≤ gamma / rho) (hPiPlus : gamma / rho ≤ piPlus) (g : ℝ) :
    let dStar := optTotalConsumption LInv dBar piPlus piMinus tau rho gamma eUnder eOver g
    let eStar := optStorageControl LInv dBar tau rho gamma eUnder eOver g
    eStar = if g ≤ dStar then max (g - dStar) (-eUnder) else min (g - dStar) eOver := by
  intro dStar eStar
  obtain ⟨hOrd1, hOrd2, hOrd3, hOrd4, hOrd5⟩ :=
    thm_OptSD_threshold_order dBar hAnti heUnder heOver hPiMinus hEff hPiPlus
  have heStar_mem := optStorageControl_mem_Icc LInv dBar tau rho gamma heUnder heOver g
  simp only [dStar, optTotalConsumption_def, optNetConsumption_def, max_def, min_def]
  by_cases h1 : g < deltaPlus LInv dBar piPlus eUnder
  · have he : eStar = -eUnder := by simp [eStar, optStorageControl_def, lt_of_lt_of_le h1 hOrd1]
    simp only [h1, ↓reduceIte, he]; split_ifs <;> linarith
  · by_cases h2 : g ≤ deltaMinus LInv dBar piMinus eOver
    · simp only [h1, h2, ↓reduceIte]; split_ifs <;> linarith [heStar_mem.1, heStar_mem.2]
    · have h_gt : sigmaMinus LInv dBar gamma tau eOver < g := lt_of_le_of_lt hOrd5 (not_le.mp h2)
      have he : eStar = eOver := by
        simp only [eStar, optStorageControl_def]; split_ifs <;> linarith
      simp only [h1, h2, ↓reduceIte, he]; split_ifs <;> linarith

/-- For $g \ge 0$ and $\underline{e} \ge 0$, $e^\ast(g) \le g$. -/
theorem prop_OptS_le_gen (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (tau rho gamma eOver : ℝ) {g : ℝ} (heUnder : 0 ≤ eUnder) (hg : 0 ≤ g) :
    optStorageControl LInv dBar tau rho gamma eUnder eOver g ≤ g := by
  have hPos1 := aggInvMarginalUtility_nonneg LInv dBar (gamma / rho)
  have hPos2 := aggInvMarginalUtility_nonneg LInv dBar (tau * gamma)
  simp only [optStorageControl_def, sigmaPlusO_def, sigmaMinus_def, sigmaMinusO_def]
  split_ifs <;> linarith

/-- Optimal storage operation $e^\ast(g)$ given a fixed total consumption $\hat{d}$. -/
noncomputable def passiveOptStorageControl (dHat eUnder eOver g : ℝ) : ℝ :=
  if g ≤ dHat then max (g - dHat) (-eUnder) else min (g - dHat) eOver

theorem passiveOptStorageControl_def (dHat eUnder eOver g : ℝ) :
    passiveOptStorageControl dHat eUnder eOver g =
      if g ≤ dHat then max (g - dHat) (-eUnder) else min (g - dHat) eOver := by rfl

/-- Three-zone DG-adjusted consumption form of `passiveOptStorageControl` in $\tilde{d} = \hat{d} -
g$. -/
theorem passiveOptStorageControl_eq_threeZone (dHat : ℝ)
    (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver) (g : ℝ) :
    passiveOptStorageControl dHat eUnder eOver g =
      if -(dHat - g) < -eUnder then -eUnder
      else if -(dHat - g) ≤ eOver then -(dHat - g)
      else eOver := by
  rw [passiveOptStorageControl_def]; simp only [max_def, min_def]; split_ifs <;> linarith

/-- For $\underline{e}, \overline{e} \ge 0$, `passiveOptStorageControl` lies in $[-\underline{e},
\overline{e}]$. -/
theorem prop_PassivePros_mem_Icc (dHat : ℝ) (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver) (g : ℝ) :
    passiveOptStorageControl dHat eUnder eOver g ∈ Set.Icc (-eUnder) eOver := by
  rw [passiveOptStorageControl_eq_threeZone dHat heUnder heOver g]
  split_ifs <;> exact ⟨by linarith, by linarith⟩

/-- Direct optimality of the two-branch storage rule given any consumption bundle $d$ over
$e \in [-\underline{e}, \overline{e}]$. -/
theorem prop_OptS_maximizes_stageCooptObjective (U : Fin K → ℝ → ℝ) (d : Fin K → ℝ)
    (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver) (hPiMinus : piMinus ≤ tau * gamma)
    (hEff : tau * gamma ≤ gamma / rho) (hPiPlus : gamma / rho ≤ piPlus) (g : ℝ) :
    let dTot := totalConsumption d
    let eStar := if g ≤ dTot then max (g - dTot) (-eUnder) else min (g - dTot) eOver
    eStar ∈ Set.Icc (-eUnder) eOver ∧
      (0 ≤ dTot → 0 ≤ g → eStar ≤ g) ∧
      ∀ e ∈ Set.Icc (-eUnder) eOver,
        stageCooptObjective U piPlus piMinus tau rho gamma d e g ≤
          stageCooptObjective U piPlus piMinus tau rho gamma d eStar g := by
  intro dTot eStar
  have heStar_def : eStar = passiveOptStorageControl dTot eUnder eOver g := rfl
  have heStar_eq := passiveOptStorageControl_eq_threeZone dTot heUnder heOver g
  refine ⟨heStar_def ▸ prop_PassivePros_mem_Icc dTot heUnder heOver g,
    fun hdTot hg ↦ by dsimp only [eStar]; simp only [max_def, min_def]; split_ifs <;> linarith,
    fun e he ↦ ?_⟩
  have h_shadow : ∃ lam ∈ Set.Icc piMinus piPlus,
      gamma * socDelta tau rho e - lam * e ≤ gamma * socDelta tau rho eStar - lam * eStar ∧
      nemPayment piPlus piMinus 0 (netConsumption d eStar g) -
        lam * netConsumption d eStar g = 0 := by
    by_cases h1 : -(dTot - g) < -eUnder
    · have heS : eStar = -eUnder := by rw [heStar_def, heStar_eq]; simp only [h1, ↓reduceIte]
      have hzS : 0 ≤ netConsumption d eStar g := by
        rw [netConsumption_def, heS]; change 0 ≤ dTot + -eUnder - g; linarith
      exact ⟨piPlus, ⟨le_trans hPiMinus (le_trans hEff hPiPlus), le_rfl⟩,
        heS ▸ (storage_lagrangian_le_of_discharge heUnder hEff hPiPlus he.1).1,
        nemPayment_sub_piPlus_mul_eq_zero_of_nonneg piPlus piMinus hzS⟩
    · by_cases h2 : -(dTot - g) ≤ eOver
      · have heS : eStar = -(dTot - g) := by
          rw [heStar_def, heStar_eq]; simp only [h1, h2, ↓reduceIte]
        have hzS : netConsumption d eStar g = 0 := by
          rw [netConsumption_def, heS]; change dTot + -(dTot - g) - g = 0; ring
        rcases le_total eStar 0 with heS_sign | heS_sign
        · exact ⟨gamma / rho, ⟨le_trans hPiMinus hEff, hPiPlus⟩,
            (storage_lagrangian_le_of_eq_discharge_rate hEff rfl heS_sign).2,
            nemPayment_sub_lam_mul_eq_zero_of_zero piPlus piMinus (gamma / rho) hzS⟩
        · exact ⟨tau * gamma, ⟨hPiMinus, le_trans hEff hPiPlus⟩,
            (storage_lagrangian_le_of_eq_charge_rate hEff rfl heS_sign).2,
            nemPayment_sub_lam_mul_eq_zero_of_zero piPlus piMinus (tau * gamma) hzS⟩
      · have heS : eStar = eOver := by rw [heStar_def, heStar_eq]; simp only [h1, h2, ↓reduceIte]
        have hzS : netConsumption d eStar g ≤ 0 := by
          rw [netConsumption_def, heS]; change dTot + eOver - g ≤ 0; linarith [not_le.mp h2]
        exact ⟨piMinus, ⟨le_rfl, le_trans hPiMinus (le_trans hEff hPiPlus)⟩,
          heS ▸ (storage_lagrangian_le_of_charge heOver hPiMinus hEff he.2).1,
          nemPayment_sub_piMinus_mul_eq_zero_of_nonpos piPlus piMinus hzS⟩
  rcases h_shadow with ⟨lam, hlam_mem, h_stor_le, h_nem_star⟩
  rw [stageCooptObjective_lagrangian_decomp U piPlus piMinus tau rho gamma lam d e g,
    stageCooptObjective_lagrangian_decomp U piPlus piMinus tau rho gamma lam d eStar g,
    h_nem_star]
  linarith [lam_mul_le_nemPayment hlam_mem.1 hlam_mem.2 (netConsumption d e g)]

/-- For any fixed $\hat{d}$ and $e \in [-\underline{e}, \overline{e}]$, `passiveOptStorageControl`
minimizes $|z|$. -/
theorem prop_PassivePros_minimizes_abs_netConsumption (dHat : Fin K → ℝ)
    (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver) (g : ℝ) {e : ℝ} (he : e ∈ Set.Icc (-eUnder) eOver) :
    |netConsumption dHat (passiveOptStorageControl (totalConsumption dHat) eUnder eOver g) g| ≤
      |netConsumption dHat e g| := by
  simp only [netConsumption_def,
    passiveOptStorageControl_eq_threeZone (totalConsumption dHat) heUnder heOver g]
  split_ifs with h1 h2
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith [he.1])]; linarith [he.1]
  · rw [show totalConsumption dHat + -(totalConsumption dHat - g) - g = 0 by ring, abs_zero]
    exact abs_nonneg _
  · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith [he.2])]; linarith [he.2]

/-- Under $\tau, \rho \in (0, 1]$, $\gamma \ge 0$, $\pi^- \le \tau \gamma$, and $\gamma / \rho \le
\pi^+$, `passiveOptStorageControl` maximizes `stageCooptObjective` over $e \in [-\underline{e},
\overline{e}]$. -/
theorem prop_PassivePros_maximizes_stageCooptObjective (U : Fin K → ℝ → ℝ) (dHat : Fin K → ℝ)
    (htau0 : 0 < tau) (htau1 : tau ≤ 1) (hrho0 : 0 < rho) (hrho1 : rho ≤ 1)
    (hgamma : 0 ≤ gamma) (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver)
    (hPiMinus : piMinus ≤ tau * gamma) (hPiPlus : gamma / rho ≤ piPlus) (g : ℝ)
    {e : ℝ} (he : e ∈ Set.Icc (-eUnder) eOver) :
    stageCooptObjective U piPlus piMinus tau rho gamma dHat e g ≤
      stageCooptObjective U piPlus piMinus tau rho gamma dHat
        (passiveOptStorageControl (totalConsumption dHat) eUnder eOver g) g :=
  (prop_OptS_maximizes_stageCooptObjective U dHat heUnder heOver hPiMinus
    (tau_mul_gamma_le_gamma_div_rho htau0 htau1 hrho0 hrho1 hgamma) hPiPlus g).2.2 e he

end StructuralAndPassive

/-! ### Source Discrepancy Counterexample Theorems -/

/-- Literal seven-branch device consumption expression applying $f_k \circ f^{-1}$ to $\gamma /
\rho$ and $\tau \gamma$ in the 3rd and 5th branches instead of $f_k(\gamma / \rho)$ and $f_k(\tau
\gamma)$. -/
noncomputable def literalDbfAstDeviceConsumption {K : ℕ} (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus tau rho gamma eUnder eOver g : ℝ) (k : Fin K) : ℝ :=
  if g ≤ deltaPlus LInv dBar piPlus eUnder then invMarginalUtility LInv dBar k piPlus
  else if g ≤ sigmaPlus LInv dBar gamma rho eUnder then
    invMarginalUtility LInv dBar k (aggInvMarginalUtilityInv LInv dBar (g + eUnder))
  else if g ≤ sigmaPlusO LInv dBar gamma rho then
    invMarginalUtility LInv dBar k (aggInvMarginalUtilityInv LInv dBar (gamma / rho))
  else if g ≤ sigmaMinusO LInv dBar gamma tau then
    invMarginalUtility LInv dBar k (aggInvMarginalUtilityInv LInv dBar g)
  else if g ≤ sigmaMinus LInv dBar gamma tau eOver then
    invMarginalUtility LInv dBar k (aggInvMarginalUtilityInv LInv dBar (tau * gamma))
  else if g ≤ deltaMinus LInv dBar piMinus eOver then
    invMarginalUtility LInv dBar k (aggInvMarginalUtilityInv LInv dBar (g - eOver))
  else invMarginalUtility LInv dBar k piMinus

private lemma quad1_inv_agg {pi : ℝ} (hpi : pi ∈ Set.Icc (0 : ℝ) 10) :
    invMarginalUtility (fun _ : Fin 1 ↦ quadMarginalUtilityInv 10 2) (fun _ ↦ 5) 0 pi =
      (10 - pi) / 2 ∧
      aggInvMarginalUtility (fun _ : Fin 1 ↦ quadMarginalUtilityInv 10 2) (fun _ ↦ 5) pi =
        (10 - pi) / 2 := by
  have h : invMarginalUtility (fun _ : Fin 1 ↦ quadMarginalUtilityInv 10 2) (fun _ ↦ 5) 0 pi =
      (10 - pi) / 2 := by
    simp only [invMarginalUtility_def, quadMarginalUtilityInv_def]
    rw [min_eq_left (by linarith [hpi.1]), max_eq_right (by linarith [hpi.2])]
  exact ⟨h, by rw [aggInvMarginalUtility_def, Fin.sum_univ_one, h]⟩

private lemma quad1_stageCooptObjective (piPlus piMinus gamma : ℝ) {d : Fin 1 → ℝ}
    (hd : d 0 ≤ 5) (e g : ℝ) :
    stageCooptObjective (fun _ : Fin 1 ↦ quadUtility 10 2) piPlus piMinus 1 1 gamma d e g =
      (10 * d 0 - (d 0) ^ 2) -
        (piPlus * max 0 (d 0 + e - g) - piMinus * max 0 (-(d 0 + e - g))) + gamma * e := by
  simp only [stageCooptObjective_def, prosumerSurplus_def, totalUtility_def, Fin.sum_univ_one,
    netConsumption_def, totalConsumption_def, quadUtility_def, nemPayment_def, socDelta_def,
    posPart_def, negPart_def, one_mul, div_one]
  rw [show (10 : ℝ) / 2 = 5 by norm_num]; simp only [hd, ↓reduceIte]
  have h : max 0 e - max 0 (-e) = e := by simp only [max_def]; split_ifs <;> linarith
  rw [h]; ring

/-- On $U(d) = 10d - d^2$ ($\overline{d} = 5$) with $\pi^+ = 6$, $\pi^- = 2$, $\tau = \rho = 1$,
$\gamma = 4$, $\underline{e} = \overline{e} = 1$, and $g = 5 / 2 \in (\sigma^+, \sigma^{+o}]$,
`optDeviceConsumption` gives $d^\ast = 3$ (objective $19$) while `literalDbfAstDeviceConsumption`
gives $4 \ne 3$ (objective $16 < 19$). -/
theorem errata_thm_OptSD_dbf_ast_discrepancy :
    let U : Fin 1 → ℝ → ℝ := fun _ ↦ quadUtility 10 2
    let LInv : Fin 1 → ℝ → ℝ := fun _ ↦ quadMarginalUtilityInv 10 2
    let dBar : Fin 1 → ℝ := fun _ ↦ 5
    let dOpt := optDeviceConsumption LInv dBar 6 2 1 1 4 1 1 (5 / 2)
    let dLit := literalDbfAstDeviceConsumption LInv dBar 6 2 1 1 4 1 1 (5 / 2)
    let eOpt := optStorageControl LInv dBar 1 1 4 1 1 (5 / 2)
    SandwichedSalvage 6 2 1 1 4 ∧
      (1 : ℝ) ≤ deltaPlus LInv dBar 6 1 ∧
      sigmaPlus LInv dBar 4 1 1 < (5 / 2 : ℝ) ∧
      (5 / 2 : ℝ) ≤ sigmaPlusO LInv dBar 4 1 ∧
      totalConsumption dOpt = optTotalConsumption LInv dBar 6 2 1 1 4 1 1 (5 / 2) ∧
      totalConsumption dOpt = 3 ∧
      totalConsumption dLit = 4 ∧
      totalConsumption dLit ≠ optTotalConsumption LInv dBar 6 2 1 1 4 1 1 (5 / 2) ∧
      stageCooptObjective U 6 2 1 1 4 dLit eOpt (5 / 2) <
        stageCooptObjective U 6 2 1 1 4 dOpt eOpt (5 / 2) := by
  intro U LInv dBar dOpt dLit eOpt
  have hAgg (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 10) := (quad1_inv_agg hp).2
  have hDP : deltaPlus LInv dBar 6 1 = 1 := by
    rw [deltaPlus_def, hAgg 6 ⟨by norm_num, by norm_num⟩]; norm_num
  have hSP : sigmaPlus LInv dBar 4 1 1 = 2 := by
    rw [sigmaPlus_def, div_one, hAgg 4 ⟨by norm_num, by norm_num⟩]; norm_num
  have hSPO : sigmaPlusO LInv dBar 4 1 = 3 := by
    rw [sigmaPlusO_def, div_one, hAgg 4 ⟨by norm_num, by norm_num⟩]; norm_num
  have hDM : deltaMinus LInv dBar 2 1 = 5 := by
    rw [deltaMinus_def, hAgg 2 ⟨by norm_num, by norm_num⟩]; norm_num
  have heOpt : eOpt = -(1 / 2 : ℝ) := by
    simp only [eOpt, optStorageControl_def, hSP, hSPO]; norm_num
  have hTotOpt : optTotalConsumption LInv dBar 6 2 1 1 4 1 1 (5 / 2) = 3 := by
    rw [optTotalConsumption_def, optNetConsumption_def]; simp only [hDP, hDM]
    change (if (5 / 2 : ℝ) < 1 then 1 - 5 / 2 else if 5 / 2 ≤ 5 then 0 else 5 - 5 / 2) - eOpt +
      5 / 2 = 3; rw [heOpt]; norm_num
  have hdOpt0 : dOpt 0 = 3 := by
    simp only [dOpt, optDeviceConsumption_def, hDP, hSP, hSPO]; norm_num
    rw [(quad1_inv_agg ⟨by norm_num, by norm_num⟩).1]; norm_num
  have hdLit0 : dLit 0 = 4 := by
    have hEq : aggInvMarginalUtility LInv dBar (aggInvMarginalUtilityInv LInv dBar 4) = 4 := by
      rw [aggInvMarginalUtilityInv_def]
      exact Function.invFun_eq ⟨2, by rw [hAgg 2 ⟨by norm_num, by norm_num⟩]; norm_num⟩
    rw [aggInvMarginalUtility_def, Fin.sum_univ_one] at hEq
    simp only [dLit, literalDbfAstDeviceConsumption, hDP, hSP, hSPO]; norm_num; exact hEq
  have hTot_dOpt : totalConsumption dOpt = 3 := by simp [totalConsumption_def, hdOpt0]
  have hTot_dLit : totalConsumption dLit = 4 := by simp [totalConsumption_def, hdLit0]
  refine ⟨by simp [SandwichedSalvage]; norm_num, by linarith, by linarith, by linarith,
    by linarith, hTot_dOpt, hTot_dLit, by linarith, ?_⟩
  rw [quad1_stageCooptObjective 6 2 4 (by linarith), quad1_stageCooptObjective 6 2 4 (by linarith),
    hdLit0, hdOpt0, heOpt]; norm_num

/-- Zero-boundary witness when $\underline{e} > f(\pi^+)$: on $U(d) = 10d - d^2$ ($\overline{d} =
5$) with $\pi^+ = 8$, $\pi^- = 2$, $\tau = \rho = 1$, $\gamma = 4$, and $\underline{e} =
\overline{e} = 4 > f(\pi^+) = 1$, at $g = 0$ `(optDeviceConsumption, optStorageControl)` gives
$(3, -3)$ with $z^\ast = 0$ and optimal objective $9$, whereas `(optDeviceConsumptionLe,
optStorageControlLe)` gives $(1, -4)$ with $z = -3$ and objective $-1 < 9$. -/
theorem errata_thm_OptSD_zero_boundary_discrepancy :
    let U : Fin 1 → ℝ → ℝ := fun _ ↦ quadUtility 10 2
    let LInv : Fin 1 → ℝ → ℝ := fun _ ↦ quadMarginalUtilityInv 10 2
    let dBar : Fin 1 → ℝ := fun _ ↦ 5
    let dOpt := optDeviceConsumption LInv dBar 8 2 1 1 4 4 4 0
    let eOpt := optStorageControl LInv dBar 1 1 4 4 4 0
    let dLe := optDeviceConsumptionLe LInv dBar 8 2 1 1 4 4 4 0
    let eLe := optStorageControlLe LInv dBar 1 1 4 4 4 0
    SandwichedSalvage 8 2 1 1 4 ∧
      aggInvMarginalUtility LInv dBar 8 < 4 ∧
      deltaPlus LInv dBar 8 4 = 0 ∧
      sigmaPlus LInv dBar 4 1 4 = 0 ∧
      (∀ d ∈ consumptionSet dBar, ∀ e ∈ Set.Icc (-4 : ℝ) 4,
        stageCooptObjective U 8 2 1 1 4 d e 0 ≤
          stageCooptObjective U 8 2 1 1 4 dOpt eOpt 0) ∧
      netConsumption dOpt eOpt 0 = optNetConsumption LInv dBar 8 2 4 4 0 ∧
      netConsumption dOpt eOpt 0 = 0 ∧
      netConsumption dLe eLe 0 = -3 ∧
      eLe * netConsumption dLe eLe 0 > 0 ∧
      stageCooptObjective U 8 2 1 1 4 dLe eLe 0 <
        stageCooptObjective U 8 2 1 1 4 dOpt eOpt 0 := by
  intro U LInv dBar dOpt eOpt dLe eLe
  have hAgg8 : aggInvMarginalUtility LInv dBar 8 = 1 := by
    rw [(quad1_inv_agg ⟨by norm_num, by norm_num⟩).2]; norm_num
  have hAgg4 : aggInvMarginalUtility LInv dBar 4 = 3 := by
    rw [(quad1_inv_agg ⟨by norm_num, by norm_num⟩).2]; norm_num
  have hDP : deltaPlus LInv dBar 8 4 = 0 := by rw [deltaPlus_def, hAgg8]; norm_num
  have hSP : sigmaPlus LInv dBar 4 1 4 = 0 := by rw [sigmaPlus_def, div_one, hAgg4]; norm_num
  have hSPO : sigmaPlusO LInv dBar 4 1 = 3 := by rw [sigmaPlusO_def, div_one, hAgg4]
  have hDM : deltaMinus LInv dBar 2 4 = 8 := by
    rw [deltaMinus_def, (quad1_inv_agg ⟨by norm_num, by norm_num⟩).2]; norm_num
  have hdLe0 : dLe 0 = 1 := by
    simp only [dLe, optDeviceConsumptionLe, hDP, le_rfl, ↓reduceIte]
    rw [(quad1_inv_agg ⟨by norm_num, by norm_num⟩).1]; norm_num
  have heLe : eLe = -4 := by simp [eLe, optStorageControlLe, hSP]
  have hdOpt0 : dOpt 0 = 3 := by
    simp only [dOpt, optDeviceConsumption_def, hDP, hSP, hSPO]; norm_num
    rw [(quad1_inv_agg ⟨by norm_num, by norm_num⟩).1]; norm_num
  have heOpt : eOpt = -3 := by simp only [eOpt, optStorageControl_def, hSP, hSPO]; norm_num
  have hzOpt : netConsumption dOpt eOpt 0 = 0 := by
    rw [netConsumption_def, totalConsumption_def, Fin.sum_univ_one, hdOpt0, heOpt]; norm_num
  have hzLe : netConsumption dLe eLe 0 = -3 := by
    rw [netConsumption_def, totalConsumption_def, Fin.sum_univ_one, hdLe0, heLe]; norm_num
  have hMax : ∀ d ∈ consumptionSet dBar, ∀ e ∈ Set.Icc (-4 : ℝ) 4,
      stageCooptObjective U 8 2 1 1 4 d e 0 ≤ stageCooptObjective U 8 2 1 1 4 dOpt eOpt 0 :=
    fun d hd e he ↦ thm_OptSD_maximizes_stageCooptObjective (L := fun _ ↦ quadMarginalUtility 10 2)
      (fun _ ↦ by norm_num [dBar])
      (fun _ x hx ↦ hasDerivAt_quadUtility (by norm_num) (by norm_num [dBar]) hx)
      (fun _ ↦ (strictAnti_quadMarginalUtility 10 (by norm_num)).antitone)
      (fun _ ↦ rightInverse_quadMarginalUtilityInv 10 (by norm_num))
      (fun _ ↦ continuous_quadMarginalUtilityInv 10 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl hd he
  refine ⟨by simp [SandwichedSalvage]; norm_num, by linarith, hDP, hSP, hMax,
    by simp [hzOpt, optNetConsumption_def, hDP, hDM], hzOpt, hzLe,
    by rw [hzLe, heLe]; norm_num, ?_⟩
  rw [quad1_stageCooptObjective 8 2 4 (by linarith), quad1_stageCooptObjective 8 2 4 (by linarith),
    hdLe0, hdOpt0, heLe, heOpt]; norm_num

/-- On $U(d) = 10d - d^2$ ($\overline{d} = 5$) with $\pi^+ = 6$, $\pi^- = 2$, $\tau = \rho = 1$,
$\gamma = 4$, $\underline{e} = \overline{e} = 1$, $g = 2$, and passive $\hat{d} = 2$,
`passiveOptStorageControl` selects $e^\ast = 0 \notin \{-1, 1\}$ with $|z^\ast| = 0$ and objective
$16$, whereas $\{-1, 1\}$ gives $|z| = 1$ and objective $14 < 16$. -/
theorem errata_prop_PassivePros_twoPoint_discrepancy :
    let U : Fin 1 → ℝ → ℝ := fun _ ↦ quadUtility 10 2
    let LInv : Fin 1 → ℝ → ℝ := fun _ ↦ quadMarginalUtilityInv 10 2
    let dBar : Fin 1 → ℝ := fun _ ↦ 5
    let dHat : Fin 1 → ℝ := fun k ↦ invMarginalUtility LInv dBar k 6
    let eOpt := passiveOptStorageControl (totalConsumption dHat) 1 1 2
    SandwichedSalvage 6 2 1 1 4 ∧
      dHat ∈ consumptionSet dBar ∧
      eOpt = 0 ∧
      eOpt ∈ Set.Icc (-1 : ℝ) 1 ∧
      eOpt ∉ ({(-1 : ℝ), 1} : Set ℝ) ∧
      |netConsumption dHat eOpt 2| = 0 ∧
      ∀ e ∈ ({(-1 : ℝ), 1} : Set ℝ),
        |netConsumption dHat e 2| = 1 ∧
        stageCooptObjective U 6 2 1 1 4 dHat e 2 <
          stageCooptObjective U 6 2 1 1 4 dHat eOpt 2 := by
  intro U LInv dBar dHat eOpt
  have hdHat0 : dHat 0 = 2 := by
    simp only [dHat]; rw [(quad1_inv_agg ⟨by norm_num, by norm_num⟩).1]; norm_num
  have hTot : totalConsumption dHat = 2 := by simp [totalConsumption_def, hdHat0]
  have heOpt : eOpt = 0 := by simp [eOpt, passiveOptStorageControl_def, hTot]
  refine ⟨by simp [SandwichedSalvage]; norm_num,
    invMarginalUtility_mem_consumptionSet LInv (fun _ ↦ by norm_num [dBar]) 6,
    heOpt, by rw [heOpt]; exact ⟨by norm_num, by norm_num⟩, by rw [heOpt]; simp,
    by simp [netConsumption_def, hTot, heOpt], fun e he ↦ ?_⟩
  rcases he with rfl | rfl <;>
    refine ⟨by simp [netConsumption_def, hTot], ?_⟩ <;>
    { rw [quad1_stageCooptObjective 6 2 4 (by linarith),
        quad1_stageCooptObjective 6 2 4 (by linarith), hdHat0, heOpt]; norm_num }

end Papers.arxiv_2208_09781

end
