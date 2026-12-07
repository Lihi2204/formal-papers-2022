# MTRESS 3.0 — Linearized Multi-Level Energy Storage and Residential Dispatch (`arXiv:2211.14080v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Scoped, `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization of the mathematical formulations, energy-carrier relations, and single-family home dispatch example in Patrik Schönfeldt, Sunke Schlüters, and Keno Oltmanns, *MTRESS 3.0 -- Modell Template for Residential Energy Supply Systems* (`arXiv:2211.14080v1`).

## Formalization Notes

All references below are to the compiled LaTeX source `osmses_2022-mtress_3.tex` (`arXiv:2211.14080v1`, 2022-11-25), strictly prior to `\end{document}`. Each Section 3 boundary note below is backed by a compiling counterexample on a well-formed 5-level `StorageGrid` (`fiveLevelGrid 1 10 5 5 1 1 10 10`) satisfying all standing assumptions of the paper in [`ErrataDisproofs.lean`](Papers/arxiv_2211_14080/ErrataDisproofs.lean), alongside the corresponding sharp amended theorems in [`StorageLinearization.lean`](Papers/arxiv_2211_14080/StorageLinearization.lean) and [`StorageFlows.lean`](Papers/arxiv_2211_14080/StorageFlows.lean). Routine modeling hypotheses omitted in prose (nonnegative flows, limits, and weights, positive `cE` and `maxEnergy`, and fixed active status `(1, 1, 0)` at `E_n = 0`) are also made explicit in `StorageLinearization.lean` and `StorageFlows.lean`.

### 1. Threshold ambiguity at `E(t) = E_n` under Eqs. (3b) and (4a)–(4d)

- **Source location**: `osmses_2022-mtress_3.tex:317–347` (Eq. (3b) and Eqs. (4a)–(4d)) and `406–408` (Eq. (8)).
- **Note**: Line 338 states that Eq. (4c) (`\bar{y}_n(t) = 1 - \hat{y}_n(t)`, together with Eq. (4b)) enforces `\bar{y}_n = 0` for the super-threshold regime Eq. (3b) (`E(t) ≥ E_n`), and lines 340–347 introduce Eq. (4d) (`1 = y_n(t) + \bar{y}_n(t)`) to make `\bar{y}_n` strictly the inverse status of `y_n`. Even when all status variables are binary (`y_n, \hat{y}_n, \bar{y}_n ∈ {0, 1}`) and complementarity `1 = y_n + \bar{y}_n` is enforced, at exact equality `E(t) = E_n` (or `E_{t+\Delta t} = E_n`), the assignment `(y_n, \hat{y}_n, \bar{y}_n) = (0, 0, 1)` satisfies all constraints (4a)–(4d) and (8) and permits strictly positive charging flow `P_{\mathrm{in}, n} > 0`.
- **Counterexamples**:
  - `Papers.arxiv_2211_14080.exists_at_threshold_yBar_one_instant` (`ErrataDisproofs.lean`): instantaneous feasible state on `fiveLevelGrid 1 10 5 5 1 1 10 10` at `energy = levelEnergy 1 = 3` with `y 1 = 0`, `yHat 1 = 0`, `yBar 1 = 1`, and `pIn 1 = 1 > 0`.
  - `Papers.arxiv_2211_14080.exists_at_threshold_yBar_one_discrete` (`ErrataDisproofs.lean`): discrete-time feasible 1-step schedule charging from `E_0 = 1` to `E_1 = 3 = levelEnergy 1` with `y 1 0 = 0`, `yHat 1 0 = 0`, `yBar 1 0 = 1`, and `pIn 1 0 = 2 > 0`.
- **Formalized statement**: Exact agreement with the ideal step indicator `idealStatus` holds away from the threshold (`E ≠ E_n`), where strict inequality `E > E_n` forces `\bar{y}_n = 0` and `y_n = 1`, while at `E = E_n` both `(1, 1, 0)` and `(0, 0, 1)` remain feasible (`isLinearStatusComplementary_iff_cases`, `isLinearStatusComplementary_iff_eq_idealStatuses_of_ne`, `existsUnique_isLinearStatusComplementary_of_ne` in `StorageLinearization.lean`).

### 2. Uncomplemented `y_n = \bar{y}_n = 0` ambiguity when Eq. (4d) is omitted

- **Source location**: `osmses_2022-mtress_3.tex:340–347`.
- **Note**: When explaining why Eq. (4d) (`1 = y_n(t) + \bar{y}_n(t)`) is needed, lines 345–347 refer to eliminating `y_n(t) = \bar{y}_n(t)` "i.e. at `E = E_n`, where both can be 1." Without Eq. (4d), however, `(y_n, \hat{y}_n, \bar{y}_n) = (0, 1, 0)` gives `y_n = \bar{y}_n = 0` across **every** regime `E < E_n`, `E = E_n`, and `E > E_n` (for any `0 < E_n ≤ E_{\max}` and `0 ≤ E ≤ E_{\max}`).
- **Counterexample**: `Papers.arxiv_2211_14080.exists_zero_zero_without_complementarity` (`ErrataDisproofs.lean`).
- **Formalized statement**: Including Eq. (4d) in `IsLinearStatusComplementary` eliminates both `(0, 1, 0)` and `(1, 0, 1)` across all regimes and automatically enforces binary integrality of `\hat{y}_n` and `\bar{y}_n` from `IsBinary y_n` (`IsLinearStatusComplementary.yHat_eq_y`, `IsLinearStatusComplementary.isBinary_yHat`, `IsLinearStatusComplementary.isBinary_yBar` in `StorageLinearization.lean`).

### 3. Highest-level status and discharge at `E_N = E_{\max}` on `[0, 0.3, 0.6, 0.9, 1] · E_{\max}`

- **Source location**: `osmses_2022-mtress_3.tex:351–367`, `411–417`.
- **Note**: For the 5-level grid `E_n = [0, 0.3, 0.6, 0.9, 1] · E_{\max}`, lines 413–417 explain that the lines for the lowest and highest levels are omitted because "they are always active or inactive, respectively. This implies that at any time the lowest level cannot be used for storing energy and energy at the highest level cannot be obtained from the storage." While in the discrete-time formulation (Eqs. (7)–(8)) on a strictly spaced grid with unique maximum level `E_4 = E_{\max}` the discharge flow `P_{\mathrm{out}, 4, t} = 0` indeed vanishes unconditionally (if no duplicate levels sit at `E_{\max}`), two boundary distinctions remain: (a) the status variable `y_4` itself is not forced to `0` when `E_{t+\Delta t} = E_{\max}` (`y_{4, 0} = 1` is feasible when `E_0 = E_1 = E_{\max}`), and (b) in the earlier instantaneous formulation (Eqs. (4a)–(5b)), both `y_4 = 1` and strictly positive discharge `P_{\mathrm{out}, 4} > 0` remain feasible at `E = E_{\max}`.
- **Counterexamples**:
  - `Papers.arxiv_2211_14080.exists_maxLevel_active_instant` (`ErrataDisproofs.lean`): instantaneous feasible state at `E = E_{\max} = 10` with `y 4 = 1`, `yBar 4 = 0`, and `pOut 4 = 5 > 0`.
  - `Papers.arxiv_2211_14080.exists_maxLevel_y_one_discrete` (`ErrataDisproofs.lean`): discrete-time feasible schedule with `E_0 = E_1 = 10` and `y 4 0 = 1`, paired with the proof that `s'.pOut (Fin.last 4) t = 0` holds unconditionally for all discrete-time feasible schedules on this 5-level grid.
- **Formalized statement**: `IsDiscreteStorageFeasible.out_eq_zero_at_maxEnergy_of_lt` (`StorageFlows.lean`) proves unconditionally that `s.pOut n t = 0` in the discrete-time model whenever `g.levelEnergy n = g.maxEnergy` and every other level satisfies `0 ≤ g.levelEnergy m < g.maxEnergy` (and `IsDiscreteStorageFeasible.out_eq_zero_at_maxEnergy_of_no_inflow` proves the same whenever simultaneous inflow vanishes).

### 4. Section 4 COP calibration (`cop_0_35 = 3.8`) and discrete heat-carrier return-flow reuse

- **Source location**: `osmses_2022-mtress_3.tex:146–161`, `180–185`, `507–553`.
- **Note**: Section 4 presents the `SFH` case study via Python and YAML API listings without printing the empirical COP correlation formula (giving only the `(0 °C, 35 °C)` rating point `cop_0_35 = 3.8` while Section 2 states that COPs are computed from the heat carrier and anergy sources) and without printing explicit heat-carrier network equations (citing `[9768967]`). Accordingly:
  - `sfh_nominal_cop_evaluation` and `sfhCarrier_nominal_cop_evaluation` (`CarrierDispatch.lean`) quantify over an arbitrary temperature-dependent COP correlation `copOfTemp : ℝ → ℝ → ℝ` calibrated to `copOfTemp 0 35 = sfhHeatPump.nominalCop = 3.8`, evaluated at the actual operating pairs `(3, 30)`, `(9, 30)`, `(9, 20)`, and `(9, 55)`.
  - `IsSFHFeasible` formalizes the zero-reuse decoupled-channel model (`sfhCarrier_decoupled_embedding`, `sfhCarrier_zero_reuse_le_cost`), while `IsSFHCarrierFeasible` explicitly models the discrete heat-carrier levels `[10, 20, 30, 55]` °C with `20 °C` space-heating return-flow enthalpy reuse `qReuse` up to `8 / 3` kW at `t = 1` (`sfhCarrier_optimal_cost_exact`, `sfhCarrier_strictly_improves_decoupled_of_cop_lt`).

## Source & Attribution

- **Title**: *MTRESS 3.0 -- Modell Template for Residential Energy Supply Systems*
- **Author(s) / Creators**: Patrik Schönfeldt, Sunke Schlüters, and Keno Oltmanns
- **Copyright**: Copyright © 2022 Patrik Schönfeldt, Sunke Schlüters, and Keno Oltmanns (retained under the Creative Commons Attribution 4.0 International license).
- **Source Preprint**: `arXiv:2211.14080v1` ([https://arxiv.org/abs/2211.14080](https://arxiv.org/abs/2211.14080), publication date `2022-11-25`), staged at `osmses_2022-mtress_3.tex` (compiled source strictly before `\end{document}`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — canonical URL [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/), full legalcode [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Pursuant to Section 5 of CC BY 4.0 ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)), this adapted formalization is provided as-is without warranties of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 formalization modules (`Papers/arxiv_2211_14080/*.lean`) and [`README.md`](README.md) are an AI-generated formalization adapted from the source preprint: mathematical models, linearizations, concrete examples, and claims were translated into Lean 4 declarations with machine-checked proofs.
- **Non-Endorsement Notice**: Neither the original authors/creators nor the licensor endorse this adapted formalization or imply affiliation with it.

## Scope

- **Modules**: [`Papers/arxiv_2211_14080/*.lean`](Papers/arxiv_2211_14080/), exposing all declarations in `namespace Papers.arxiv_2211_14080`.
- **Mathematical coverage (scoped)**: Formalizes the mathematical formulations and concrete numerical dispatch problem of the preprint:
  - **Section 2 (Energy Carrier)**: discrete heat-carrier temperature levels and reference-temperature sensible enthalpy accounting, compatible fixed-temperature heat demands (including `effectiveLevels` incorporating `refTemp`, `massFlowCp`, `supplyEnthalpy`, and `returnEnthalpy`), instantaneous and cumulative anergy-source extraction constraints, linear heat-pump COP conversion, `HeatPump` specifications, and two-part electricity tariffs.
  - **Section 3 (Linearized Formulation of Energy Storage, Eqs. (1)–(8))**: energy–pressure discretization, ideal piecewise binary indicator specification, MILP ratio linearization with complementary constraint $1 = y_n + \bar{y}_n$, per-level and weighted aggregate power bounds, thermodynamic pressure ordering ($p_{\mathrm{out}} \le p \le p_{\mathrm{in}}$), end-of-step discrete-time level non-crossing, naive start-of-step level-crossing counterexample, and the concrete 5-level grid $E_n = [0, 0.3, 0.6, 0.9, 1] \cdot E_{\max}$ with a nontrivial 2-step feasible schedule.
  - **Section 4 (`Example`)**: exact single-family home (`SFH`) dispatch models—both the decoupled-channel dispatch (`IsSFHFeasible`, corresponding to zero return-flow reuse `qReuse = 0`) and the coupled `[10, 20, 30, 55]` °C discrete heat-carrier dispatch (`IsSFHCarrierFeasible`, modeling `20 °C` return-flow enthalpy reuse up to `8 / 3` kW at `t = 1`)—together with global electricity-cost optimality across valid COP schedules, calibrated nominal `cop_0_35 = 3.8` evaluations over general temperature-dependent correlations `copOfTemp`, and equivalence between the Python and YAML model specifications.
  - **Omitted non-mathematical / external software parts**: Software architecture narrative, Python API helpers, YAML/CSV parsing conventions (`"NaN"` interval markers), Pandas/graphviz plotting (Sections 1, 2.5, 4, 5), externally cited stratified heat-storage dynamics, and unprinted empirical heat-pump COP correlation formulas lie outside the formalizable mathematical scope of this paper.
- **Reused infrastructure**: Reuses `Optimization.IsBinary` from `PaperLib.Optimization.BigM.IntervalIndicator` together with standard `Mathlib` types (`ℝ`, `Fin`, `Finset`, `Set`).
- **Formalization notes**: Three Section 3 boundary discrepancies and Section 4 COP/heat-carrier modeling scope notes (addressing `osmses_2022-mtress_3.tex:146–161, 183–184, 507–553`, where empirical COP correlations beyond `cop_0_35 = 3.8` and discrete heat-carrier network equations beyond `[9768967]` are omitted in the paper) are documented in `## Formalization Notes` and [`ErrataDisproofs.lean`](Papers/arxiv_2211_14080/ErrataDisproofs.lean).

## Source-to-Lean Correspondence

| Module | Lines | Source Scope (`osmses_2022-mtress_3.tex`) | Key Lean Declarations |
|:--- | ---: |:--- |:--- |
| [`StorageLinearization.lean`](Papers/arxiv_2211_14080/StorageLinearization.lean) | 661 | Sec. 3 (Linearized Formulation of Energy Storage), Eqs. (1)–(4d) (lines 280–348) | `storageEnergy`, `levelEnergy`, `idealStatus`, `idealInvStatus`, `IsIdealStatus`, `IsLinearStatusRelaxed`, `IsLinearStatusFull`, `IsLinearStatusComplementary`, `isLinearStatusComplementary_iff_cases`, `existsUnique_isLinearStatusComplementary_of_ne`, `existsUnique_isLinearStatusComplementary_storageEnergy_of_ne` |
| [`StorageFlows.lean`](Papers/arxiv_2211_14080/StorageFlows.lean) | 949 | Sec. 3, Eqs. (5a)–(8) & 5-level grid (lines 349–433) | `StorageGrid`, `IsPowerFlowBounded`, `IsWeightedFlowBounded`, `IsStorageInstantFeasible`, `IsStorageInstantFeasible.pressure_ordering_of_pos`, `DiscreteStorageSchedule`, `IsDiscreteStorageFeasible`, `IsDiscreteStorageFeasible.level_le_endEnergy_of_out_pos`, `IsDiscreteStorageFeasible.out_eq_zero_at_maxEnergy_of_lt`, `IsNaiveStartStepFeasible`, `fiveLevelGrid`, `naive_start_step_crosses_all_levels`, `fiveLevelTwoStepSchedule_feasible` |
| [`CarrierDispatch.lean`](Papers/arxiv_2211_14080/CarrierDispatch.lean) | 1487 | Sec. 2 (Energy Carrier, lines 128–244) & Sec. 4 `Example` (lines 434–642) | `HeatCarrier`, `HeatDemand`, `HeatPump`, `sensibleEnthalpy_eq_zero_of_eq_ref`, `AnergySource`, `HeatPumpConversion`, `ElectricityTariff`, `electricityCost`, `sfhHeatCarrier_isWellOrdered`, `sfhSpaceHeating_isCompatible`, `sfhHotWater_isCompatible`, `SFHSchedule`, `IsSFHFeasible`, `sfh_optimal_cost_exact`, `sfh_nominal_cop_evaluation`, `SFHCarrierSchedule`, `IsSFHCarrierFeasible`, `sfhCarrier_optimal_cost_exact`, `sfhCarrier_strictly_improves_decoupled_of_cop_lt`, `sfhCarrier_nominal_cop_evaluation`, `sfh_python_yaml_equivalent` |
| [`ErrataDisproofs.lean`](Papers/arxiv_2211_14080/ErrataDisproofs.lean) | 366 | Sec. 3 boundary & complementarity checks (lines 317–417) | `exists_at_threshold_yBar_one_instant`, `exists_at_threshold_yBar_one_discrete`, `exists_zero_zero_without_complementarity`, `exists_maxLevel_active_instant`, `exists_maxLevel_y_one_discrete` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2211_14080.CarrierDispatch Papers.arxiv_2211_14080.StorageLinearization Papers.arxiv_2211_14080.StorageFlows Papers.arxiv_2211_14080.ErrataDisproofs
lake exe axioms --module Papers.arxiv_2211_14080.CarrierDispatch
```
