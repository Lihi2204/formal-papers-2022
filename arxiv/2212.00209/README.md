# Risk-Averse Self-Scheduling of Storage in Decentralized Markets (`arXiv:2212.00209v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the analytical optimization framework, Conditional Value-at-Risk ($\mathrm{CVaR}$) linear-programming equivalence, shrinking-horizon rolling-window execution, comparative statics, and case-study benchmark theorems from `arXiv:2212.00209v3`.

## Formalization Notes

The notes below record one minor typographical discrepancy observed in the compiled LaTeX source of Ogun Yurdakul and Farhad Billimoria, *"Risk-Averse Self-Scheduling of Storage in Decentralized Markets"*, `arXiv:2212.00209v3` (`arXiv:2212.00209`, submitted November 30, 2022).

### 1. Typographical Repetition in the Nonnegativity Constraint (`ms.tex`, line 58, Equation (2))

- **Source location**: `ms.tex`, Section II, lines 55–59, Equation (2), in `arXiv:2212.00209v3`.
- **Printed statement**: Following Chen and Baldick (2022), Equations (1)–(2) introduce a single binary mode variable $u_k \in \{0, 1\}$ per period $k \in \mathscr{K}$ to enforce mutual exclusivity of charging and discharging:
  $$p^d_k - p^d_M u_k \le 0, \qquad p^c_k - p^c_M (1 - u_k) \le 0 \qquad \forall k \in \mathscr{K},$$
  $$u_k \in \{0, 1\}, \qquad p^c_k, p^c_k \ge 0 \qquad \forall k \in \mathscr{K}.$$
- **Note**: Equation (2) prints $p^c_k, p^c_k \ge 0$ rather than $p^c_k, p^d_k \ge 0$. When $u_k = 0$, the first inequality of Equation (1) enforces $p^d_k \le 0$ without bounding $p^d_k$ from below. Without $p^d_k \ge 0$, a schedule can set $u_k = 0$, $p^c_k > 0$, and $p^d_k < 0$ simultaneously, violating mutual exclusivity ($p^c_k p^d_k \ne 0$) while adding energy to the storage unit through the $-\frac{1}{\eta} p^d_k \frac{\kappa}{60}$ term in Equations (3)–(4).
- **Counterexample on Case Study I parameters**: `Papers.arxiv_2212_00209.exists_literalEqTwo_not_mutually_exclusive_victorianBigBattery` (`Papers/arxiv_2212_00209/StorageModel.lean`) constructs an explicit 48-period schedule on `victorianBigBattery 0` ($p^c_M = p^d_M = 300\text{ MW}$, $\eta = 0.85$, $\kappa = 30\text{ min}$, $E_m = 0$, $E_M = 450\text{ MWh}$, $E_o = 0$) satisfying Equations (1), literal (2) (`IsLiteralEqTwoFeasible`), (3)–(4), and (5) with $p^c_0 = 100 > 0$, $p^d_0 = -100 < 0$, and $p^c_0 p^d_0 \ne 0$.
- **Formalized statement**: `Papers.arxiv_2212_00209.IsBinaryPowerNonneg` (`Papers/arxiv_2212_00209/StorageModel.lean`) enforces $u_k \in \{0, 1\}$, $p^c_k \ge 0$, and $p^d_k \ge 0$ for all $k \in \mathscr{K}$. Under `IsBinaryPowerNonneg`, `Papers.arxiv_2212_00209.exists_binary_mode_iff_complementarity` proves that Equations (1)–(2) hold for some $u : \mathrm{Fin}\ K \to \mathbb{R}$ if and only if $0 \le p^c_k \le p^c_M$, $0 \le p^d_k \le p^d_M$, and $p^c_k p^d_k = 0$ for every period $k$.

## Source & Attribution

- **Title**: *Risk-Averse Self-Scheduling of Storage in Decentralized Markets*
- **Author(s)**: Ogun Yurdakul, Farhad Billimoria
- **Copyright**: Copyright © 2022 Ogun Yurdakul, Farhad Billimoria (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.00209 (`arXiv:2212.00209v3` / `arXiv:2212.00209`, submitted November 30, 2022); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized under standard Lean axioms**: Every analytical equation, constraint system, optimization problem, structural property, and theoretical mechanism in Sections II–V of `ms.tex` is formalized in `namespace Papers.arxiv_2212_00209` and proved using only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero imported megatheorems or conditional conjecture assumptions.
- **Boundary with external empirical datasets**: Section IV reports numerical case-study trajectories computed from external 2019 and June 2022 Australian National Electricity Market (NEM) price series hosted in the authors' external companion repository (along with `.png` plot files not bundled in the arXiv source archive). Those external historical time-series simulations are outside the scope of this analytical formalization. Instead, we formalize the exact physical parametrizations of both case-study batteries (`victorianBigBattery` and `escriBattery`), prove the general comparative-statics and structural theorems governing all four core conclusions of the paper, and establish exact global-optimizer theorems on representative multi-scenario benchmarks for both batteries.
- **Source discrepancy note**: Equation (2) (`ms.tex`, line 58) contains a minor typographical repetition (`p^c_k, p^c_k \ge 0` in place of `p^c_k, p^d_k \ge 0`), documented with a counterexample and repaired equivalence in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section (`ms.tex`) | Lean Module | Mathematical Content |
|:--- |:--- |:--- |
| Section II (Equations (1)–(5)) & Section IV battery parameters | `Papers.arxiv_2212_00209.StorageModel` | Pre-dispatch and scenario forecast-error price model (`scenarioPrice`, `expectedPrice`); storage parameters (`StorageParams`, `IsAdmissibleStorage`, `victorianBigBattery`, `escriBattery`); single-binary power limits (`IsPowerLimitFeasible`) and Chen–Baldick complementarity equivalence (`IsBinaryPowerNonneg`, `exists_binary_mode_iff_complementarity`); literal Eq. `(2)` counterexample (`exists_literalEqTwo_not_mutually_exclusive_victorianBigBattery`); intertemporal state-of-charge balance (`IsInitialEnergyBalance`, `IsStepEnergyBalance`, `IsEnergyBounded`, `IsStorageFeasible`) and unique closed-form trajectory (`energyTrajectory`, `energyBalance_iff_eq_energyTrajectory`); round-trip efficiency inequality (`sum_pDischarge_le_eta_sq_mul_sum_pCharge`); ESCRI power-duration bottleneck (`pCharge_lt_pChargeMax_of_capacity_bottleneck`, `escriBattery_pCharge_lt_max`); compactness (`isCompact_storageFeasibleSet`). |
| Section III (Equations (6)–(7)) & Section IV-B $\alpha$-sensitivity (`ms.tex`, lines 158–160) | `Papers.arxiv_2212_00209.ScenarioCVaR` | Scenario charging cost (`scenarioChargingCost`), empirical scenario law (`scenarioLaw`), and finite-scenario $\mathrm{VaR}$ / $\mathrm{CVaR}$ (`scenarioVaR`, `scenarioCVaR`) bridged to `ProbabilityTheory.finiteWeightMeasure`, `ProbabilityTheory.rvValueAtRisk`, and `ProbabilityTheory.rvExpectedShortfall`; Rockafellar–Uryasev LP attainment (`cvarLPObj`, `IsCVaRLPFeasible`, `tightCVaRAux`, `isLeast_cvarLPObj`); Pflug coherence and Lipschitz continuity (`isCoherentRiskMeasure_scenarioCVaR`, `continuous_scenarioCVaR_chargingCost`) vs. $\mathrm{VaR}$ non-subadditivity (`exists_chargingCost_scenarioVaR_not_subadditive`, `not_isCoherentRiskMeasure_scenarioVaR_fin3`); monotonicity in $\alpha$, risk-neutral limit $\alpha \to 0^+$ (`tendsto_scenarioCVaR_chargingCost_nhdsWithin_zero`), and finite-scenario tail saturation and worst-case limit $\alpha \to 1^-$ (`scenarioCVaR_eq_sup_of_one_sub_le`, `tendsto_scenarioCVaR_chargingCost_nhdsWithin_one`). |
| Section III (Equation (8), `RASS`, and rolling-window procedure, `ms.tex`, lines 87–97) | `Papers.arxiv_2212_00209.RiskScheduling` | Expected profit (`expectedProfit`, `expectedProfit_eq_sum_expectedPrice`); full mixed-integer `RASS` problem (`RASSSchedule`, `IsRASSFeasible`, `rassObj`, `IsRASSOptimal`) and epigraph reduction to `reducedRASSObj` (`isRASSOptimal_ofStorage_iff`, `IsRASSOptimal.reducedOptimal`); global MILP attainment (`exists_isRASSOptimal`, `rassOptVal`); risk-neutral $\beta = 0$ deterministic reduction and invariance to unbiased forecast-error spread (`isRASSOptimal_zero_beta_iff_max_expectedProfit`, `isReducedRASSOptimal_zero_beta_scenarioPrice_iff`); shrinking-horizon rolling-window execution, global trajectory feasibility, and recursive existence (`rollingWindowInitEnergy`, `IsRollingWindowRASS`, `isStorageFeasible_rollingTrajectory`, `exists_isRollingWindowRASS`). |
| Sections III–V (including Sections IV-A and IV-B) | `Papers.arxiv_2212_00209.ComparativeStatics` | Revealed-preference antitonicity of charging $\mathrm{CVaR}$ and expected profit in $\beta$ (`scenarioCVaR_anti_beta`, `expectedProfit_anti_beta`); monotonicity in $\alpha$ and $E_M$ (`rassOptVal_mono_alpha`, `rassOptVal_antitone_eMax`, `expectedProfit_zero_beta_mono_eMax`); exact two-period risk-neutral capacity scaling (`rassOptVal_twoPeriod_zero_beta_eq`, `strict_expectedProfit_gain_twoPeriod_zero_beta`) vs. high-$\beta$ capacity plateaus (`capacity_plateau_of_tail_deterrence`, `capacity_plateau_of_high_beta`); horizon-uncertainty myopic charging preference reversal (`myopic_charging_preference_reversal`); Victorian Big Battery myopic dispatch and peak scarcity shortfall (`victorianBigBattery_myopic_dispatch_and_scarcity_shortfall`); ESCRI capacity scaling vs. plateau (`escriBattery_capacity_scaling_vs_plateau`). |
| Paper Umbrella | `Papers.arxiv_2212_00209` (`Papers/arxiv_2212_00209.lean`) | Public re-export of all four modules. |

## Verification

Build and lint the complete paper formalization from the repository root with:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2212_00209
lake exe module-system Papers.arxiv_2212_00209
```
