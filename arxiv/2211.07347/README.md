# A Ride Time-Oriented Scheduling Algorithm for Dial-a-Ride Problems

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical formulations, scheduling procedures, optimality and complexity results, e-ADARP battery management theory, and concrete behavioral witnesses in Sections 2–4 of Claudia Bongiovanni, Nikolas Geroliminis, and Mor Kaspi, *A ride time-oriented scheduling algorithm for dial-a-ride problems* (`arXiv:2211.07347`).

## Formalization Notes

The notes below record mathematical and pseudocode discrepancies identified while formalizing Sections 2–4 of Claudia Bongiovanni, Nikolas Geroliminis, and Mor Kaspi, *A ride time-oriented scheduling algorithm for dial-a-ride problems* (`arXiv:2211.07347v3`, submitted 2022-11-14, updated 2023-04-21, compiled source `template.tex`). All references below are to compiled numbers and lines of `template.tex` (excluding `%`-commented lines 269–283 and the un-`\input`ed template stub). Every substantive discrepancy below is paired with a compiling Lean 4 counterexample on genuine route carriers in [`SourceErrata.lean`](Papers/arxiv_2211_07347/SourceErrata.lean), [`RecourseWitness.lean`](Papers/arxiv_2211_07347/RecourseWitness.lean), or [`BatteryManagement.lean`](Papers/arxiv_2211_07347/BatteryManagement.lean), together with the adjusted form adopted in the formalization.

### Section 2: `(LP1)` and `(LP2)` Formulations

#### 1. Service-time index in earliest-start recurrence (Eq. (5), line 163)
- **Source statement**: $ET_i = \max\{arr_i, ET_{i-1} + t_{i-1,i} + s_i\}$ for $i \in \{2,\ldots,\bar{M}\}$.
- **Note**: Precedence constraint (2) (line 146) reads $T_{i-1} + t_{i-1,i} + s_{i-1} \le T_i$, so the recurrence requires the predecessor's service duration $s_{i-1}$ rather than $s_i$.
- **Counterexample**: `Papers.arxiv_2211_07347.erratum_eq3d_earliestStart_serviceIndex` in [`SourceErrata.lean`](Papers/arxiv_2211_07347/SourceErrata.lean) exhibits a 2-node, 1-request `(LP1)`-feasible route where $T_1 = 1 < 6 = \max\{arr_1, arr_0 + t_{0,1} + s_1\}$ while `Scheduling.earliestStart` gives $1 \le T_1$.
- **Adjustment**: `Scheduling.earliestStart` uses `routeStep travel service (i-1) = travel (i-1) + service (i-1)`.

#### 2. `\max` instead of `\min` in latest-start recurrence (Eq. (6), line 166)
- **Source statement**: $LT_i = \max\{dep_i, LT_{i+1} - t_{i,i+1} - s_i\}$ for $i \in \{1,\ldots,\bar{M}-1\}$.
- **Note**: Tightening $T_i \le dep_i$ against $T_i \le T_{i+1} - t_{i,i+1} - s_i$ requires $\min$, not $\max$.
- **Counterexample**: `Papers.arxiv_2211_07347.erratum_eq3e_latestStart_maxVsMin` in [`SourceErrata.lean`](Papers/arxiv_2211_07347/SourceErrata.lean) exhibits a 2-node, 1-request route where the literal $\max$ yields $10$ while every `(LP1)`-feasible schedule satisfies $T_0 \le 2$.
- **Adjustment**: `Scheduling.latestStart` uses `min`.

#### 3. Lower summation index in excess-ride-time rewrite (Eq. (9), line 193)
- **Source statement**: $\sum_{j=P_i}^{D_i} w_j$ inside the rewritten objective (9).
- **Note**: Subtracting $\sum_{j=1}^{P_i} w_j$ from $\sum_{j=1}^{D_i} w_j$ yields $\sum_{j=P_i+1}^{D_i} w_j$ (as written in Eq. (10), line 201), excluding $w_{P_i}$, since waiting before service starts at pickup $P_i$ shifts both $T_{P_i}$ and $T_{D_i}$ equally.
- **Counterexample**: `Papers.arxiv_2211_07347.erratum_eq3i_includes_pickupWait` in [`SourceErrata.lean`](Papers/arxiv_2211_07347/SourceErrata.lean) exhibits a 2-node, 1-request route where `excessRideTime = 0` while $\sum_{j=P_0}^{D_0} w_j = 3$.
- **Adjustment**: `SchedulingLP.lean` sums over `Finset.Ioc (pickup r) (dropoff r)`.

#### 4. Unit-load assumption in objective identity (Eq. (10), line 201)
- **Source statement**: $\sum_{i=1}^n \sum_{j=P_i+1}^{D_i} w_j = \sum_{i=1}^{\bar{M}} L_i w_i$ with $L_i = \sum_{j=1}^{i-1} l_j$.
- **Note**: Double-sum exchange gives $\sum_{i=1}^{\bar{M}} L_i w_i = \sum_{r=1}^n l_{P_r} \sum_{j=P_r+1}^{D_r} w_j$, matching the unweighted excess-wait sum when $l_{P_r} = 1$ (unit request loads) and the load-weighted excess-wait sum for general loads $l_{P_r}$.
- **Counterexample**: `Papers.arxiv_2211_07347.erratum_eq3l_nonUnitLoad` in [`SourceErrata.lean`](Papers/arxiv_2211_07347/SourceErrata.lean) shows the two sums equal $1$ vs. $2$ when $l_{P_0} = 2$.
- **Adjustment**: `SchedulingLP.lean` proves both the general load-weighted identity (`sum_weightedExcessWait_eq`, `lp1_optimal_iff_lp2_optimal`) and the unit-load specialization (`sum_unitExcessWait_eq`, `lp1_unit_optimal_iff_lp2_optimal`).

#### 5. Service-duration sign in intermediate cumulative-wait bounds (lines 211 & 214)
- **Source statement**: Lines 211 and 214 (Eqs. (11)–(12)) write $ET_i - \sum_{j=1}^{i-1} t_{j,j+1} + \sum_{j=1}^{i-1} d_j - ET_1$ (and similarly with $LT_i$).
- **Note**: Solving Eq. (8) for $\sum_{j=1}^i w_j$ subtracts $\sum_{j=1}^{i-1} d_j$, as corrected immediately below in the `(LP2)` display on lines 228 and 231 (Eqs. (14)–(15)).
- **Counterexample**: `Papers.arxiv_2211_07347.erratum_eq2dd_serviceSign` in [`SourceErrata.lean`](Papers/arxiv_2211_07347/SourceErrata.lean) exhibits an `(LP2)`-feasible 2-node, 1-request route whose cumulative wait violates the `+ \sum d_j` lower bound.
- **Adjustment**: `Scheduling.minCumWait` and `Scheduling.maxCumWait` subtract `cumStep`.

### Section 3 (Sections 3 and 3.2): Algorithm 1 & Recourse Heuristic

#### 6. Single-node time-window cap in Algorithm 1 (line 259)
- **Source statement**: Line 259 caps $\delta w_j$ against the single-node slack $\Theta_j - \sum_{k=1}^j w_k$.
- **Note**: Increasing $w_j$ increases $\sum_{k=1}^r w_k$ for every node $r \ge j$, not only $r = j$. When prior waiting exists at intermediate nodes $r \in (j, i]$, the single-node cap can violate Eq. (15) at such an intermediate node $r$.
- **Counterexample**: `Papers.arxiv_2211_07347.erratum_alg1_literalTWCap_violates_upper` in [`SourceErrata.lean`](Papers/arxiv_2211_07347/SourceErrata.lean) exhibits a 3-node state where $\Theta_0 - W_0$ causes $W'_1 = 5 > 4 = \Theta_1$, whereas $\min_{j \le r \le i} (\Theta_r - W_r)$ preserves feasibility.
- **Adjustment**: `nodeTimeWindowCap` takes the minimum of $\Theta_r - W_r$ over $r \in [j, i]$.

#### 7. Active-request filter at pickup nodes in Algorithm 1 (line 259)
- **Source statement**: Line 259 filters ride-time constraints over $k \in \{P \mid k \le j \ \& \ n + k \ge j\}$.
- **Note**: Because waiting at pickup node $P_r$ does not enter Eq. (16) ($\sum_{l=P_r+1}^{D_r} w_l$), including $P_r = j$ blocks feasible waiting at a pickup node whose request has zero ride-time slack.
- **Counterexample**: `Papers.arxiv_2211_07347.erratum_alg1_literalActiveSet_blocks_pickup` in [`SourceErrata.lean`](Papers/arxiv_2211_07347/SourceErrata.lean) exhibits a 3-node, 1-request `(LP2)`-feasible route with unit travel times where waiting at pickup $0$ is feasible yet blocked by `pickup r ≤ 0`.
- **Adjustment**: `activeRequestsAt` uses the strict pickup inequality `pickup r < j ∧ j ≤ dropoff r`.

#### 8. Tight-pickup detection vs. step-10 active-request term in Algorithm 2 (lines 308 & 325)
- **Source statement**: Line 308 and prose line 325 state that nodes $j \le i$ that reached their maximum ride time can be detected via the first term of step 10 in Algorithm 1.
- **Note**: Evaluating the active-request slack over $P_r < j \le D_r$ selects nodes strictly after $P_r$ (whose waiting counts against request $r$) while omitting the tight pickup $P_r$ itself (where postponing service reduces $r$'s ride time, as described in Section 3.1 line 297).
- **Counterexample**: `Papers.arxiv_2211_07347.erratum_algRec_activeDetection_misses_pickup` in [`SourceErrata.lean`](Papers/arxiv_2211_07347/SourceErrata.lean) exhibits a 4-node, 3-request route where every node selected by active-request zero-slack yields `nodeStepCap ≤ 0`, whereas `tightRidePickups` selects pickup `1` with `nodeStepCap > 0`.
- **Adjustment**: `tightRidePickups` collects pickup nodes `j = pickup r < failIdx` with `rideTimeSlack ≤ 0`.

#### 9. Suffix-reset index `j_{l+1}` and restart index in Algorithm 2 (lines 310 & 315)
- **Source statement**: Line 310 resets $\tilde{w}_i = 0$ for $i \in \{j_{l+1},\ldots,i\}$ (colliding with the loop index $i$) and line 315 sets `start node = j_l` (whereas Algorithm 1 line 263 and line 325 prose reset all nodes following $j_l$ and restart from $j_l + 1 \le i$).
- **Note**: Using subscript $j_{l+1}$ leaves waiting times in $(j_l, j_{l+1})$ un-zeroed (and is undefined at $l = \tilde{M}$), which can block positive step capacity at $j_l$.
- **Counterexample**: `Papers.arxiv_2211_07347.erratum_algRec_literalZeroRange_blocks_recovery` in [`SourceErrata.lean`](Papers/arxiv_2211_07347/SourceErrata.lean) exhibits a 6-node, 2-request route state with tight pickups $j_1 = 1 < j_2 = 3$ at `failIdx = 5` where resetting only $\{j_2,\ldots,5\}$ leaves $w_2 = 2$ intact and forces `nodeStepCap ≤ 0` at $j_1 = 1$, whereas `zeroAfter 1 w` resets $k > 1$, yields `recourseStep = some (2, ![0, 2, 0, 0, 0, 0])`, and recovers the `(LP2)`-feasible schedule `![0, 2, 0, 0, 2, 2]`.
- **Adjustment**: `zeroAfter j_l w` zeros all $k > j_l$ and `recourseTryCandidates` restarts at `j_l + 1 ≤ failIdx` with `Ω = ∅`.

#### 10. Restart count bound `n` vs. nested suffix-reset cascades (Section 3, lines 242–243)
- **Source statement**: Lines 242–243 state that Algorithm 1 *"may be restarted as many times as the number of requests $n$"*, yielding worst-case complexity $O(n \bar{M}^2)$.
- **Note**: Because `zeroAfter j_l` resets waiting times at all nodes $> j_l$, shifting wait to an outer tight pickup $j_l$ can re-clear and re-saturate downstream tight pickups, requiring strictly more than $n$ restarts on feasible routes (so capping restarts at `maxRestarts = n` preserves the $O(n \bar{M}^2)$ runtime bound while rendering the `n`-restart procedure incomplete).
- **Counterexample**: `Papers.arxiv_2211_07347.recourse_heuristic_incomplete_witness` in [`RecourseWitness.lean`](Papers/arxiv_2211_07347/RecourseWitness.lean) exhibits an `(LP2)`/`(LP1)`-feasible 9-node, 4-request route on which `darpScheduleWithRecourse` at its default budget `maxRestarts = 4` fails (`some 8`), whereas `maxRestarts = 5` recovers feasibility (`none`).
- **Adjustment**: `darpScheduleWithRecourse` parameterizes `(maxRestarts : ℕ := n)` so the $O(n \bar{M}^2)$ bound (`darpScheduleWithRecourse_steps_le`) holds at the default budget `n` while multi-restart behavior for arbitrary `maxRestarts` is also expressible.

### Section 4: Battery Management Heuristic

#### 11. Omitted charging rate `\alpha_i` in Algorithm 3 (line 382)
- **Source statement**: Line 382 updates $B_i = B_i + E_i$.
- **Note**: By Eqs. (20)–(22) (lines 346–352), charging for duration $E_i$ adds energy $\alpha_i E_i$ rather than $E_i$.
- **Counterexample**: `Papers.arxiv_2211_07347.erratum_alg2_missingAlpha` in [`SourceErrata.lean`](Papers/arxiv_2211_07347/SourceErrata.lean) exhibits a battery-feasible 2-node route with positive travel and discharge and $\alpha_0 = 1/2$ where $B_0 + E_0 = 8 > 6 = Q$.
- **Adjustment**: `batteryHeuristicStep` updates battery inventory by `chargeRate s * E s`.

#### 12. Charging-time cap omitting travel time and downstream slacks in Algorithm 3 (line 382)
- **Source statement**: Line 382 sets $E_i = \min\{LT_{i+1} - ET_i; (Q - B_i)/\alpha_i\}$ and writes $w_i$ updates for all $i \in \{i,\ldots,\bar{M}\}$.
- **Note**: Constraints (24)–(25) (lines 358–361) enforce $E_i = T_{i+1} - t_{i,i+1} - T_i$, so $LT_{i+1} - ET_i$ omits arc travel time $t_{i,i+1}$, downstream latest-start slacks $\min_{k \ge i+1}(LT_k - T_k)$, and the nonnegativity clamp, while downstream start times should be shifted uniformly by $\delta$.
- **Counterexample**: `Papers.arxiv_2211_07347.erratum_alg2_chargingCap_exceeds_travel` in [`SourceErrata.lean`](Papers/arxiv_2211_07347/SourceErrata.lean) exhibits a 2-node, 1-request route where $LT_1 - ET_0 = 5$ yet every e-ADARP-feasible schedule must satisfy $E_0 \le 2$.
- **Adjustment**: `batteryHeuristicStep` bounds additional charging delay by $\min_{k > s} (LT_k - T_k)$ starting from $T_{s+1} - t_{s,s+1} - T_s$ and shifts downstream start times via `shiftFrom`.

#### 13. Omitted terminal battery check `B_M \ge r Q` in Algorithm 3 (lines 379–383)
- **Source statement**: Lines 379–383 check only $B_i < 0$ inside the loop and omit Eq. (23) ($B_M \ge r Q$).
- **Counterexample**: `Papers.arxiv_2211_07347.erratum_alg2_omits_terminalCheck` in [`SourceErrata.lean`](Papers/arxiv_2211_07347/SourceErrata.lean) exhibits a 2-node stationless route with $B = [5, 3] \ge 0$ everywhere that fails $B_1 \ge r Q = 5$.
- **Adjustment**: `batteryManagementHeuristic` checks both nonnegativity at every node and `minEndRatio * batteryCap ≤ B (Fin.last m)`.

#### 14. Single-station vs. multi-station greedy completeness (Section 4.1 prose, line 388)
- **Source statement**: Line 388 states both that failing to satisfy battery constraints under maximal early charging rules out any other recharging plan and, at the end of the same paragraph, that maximizing charging at station $i$ may reduce recharging opportunities at subsequent stations.
- **Resolution & counterexample**: The first claim holds for at most one charging station (`isBatteryFeasible_empty_stations_iff` and `single_station_greedy_max_terminal_battery` in [`BatteryManagement.lean`](Papers/arxiv_2211_07347/BatteryManagement.lean)), while the second caveat governs multi-station routes: `Papers.arxiv_2211_07347.eadarp_two_station_suboptimal_witness_fin5` in [`BatteryManagement.lean`](Papers/arxiv_2211_07347/BatteryManagement.lean) constructs a 5-node, 2-station route where the repaired greedy heuristic returns `check = false` even though an e-ADARP-feasible schedule exists.

### Notational Normalizations

The following minor typographical variations in `template.tex` were normalized without altering mathematical content:
- Section 2 alternates between $s_i$ and $d_i$ for node service duration; the formalization uses a single parameter `service`.
- Line 261 of Algorithm 1 writes $\delta w_j < \Delta_i - \sum_{k=1}^i w_k$ after line 260 updates $w_j$ (intended as the pre-update shortage, equivalently $\sum_{k=1}^i w'_k < \Delta_i$ post-update).
- Line 314 of Algorithm 2 writes $\delta w_j$ for $\delta \tilde{w}_{j_l}$.
- Line 340 (Eq. (18)) includes an unbound `, i \neq j` alongside $i \in \{1,\ldots,M-1\} \setminus \mathcal{S}$ (absent from Eq. (19)).
- Outer `while check = true` wrappers (Algorithm 1 line 254, Algorithm 3 line 378) are modeled as structural traversals over `Fin (m + 1)` / `Fin m` and `maxRestarts`.

## Source & Attribution

- **Title**: *A ride time-oriented scheduling algorithm for dial-a-ride problems*
- **Author(s)**: Claudia Bongiovanni, Nikolas Geroliminis, Mor Kaspi
- **Copyright**: Copyright © 2022 Claudia Bongiovanni, Nikolas Geroliminis, Mor Kaspi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.07347v3 (`arXiv:2211.07347v3`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source version**: Formalized against the compiled LaTeX source `template.tex` (`arXiv:2211.07347v3`, submitted 2022-11-14, updated 2023-04-21; 731 compiled lines). The un-`\input`ed template stub in `Style and Template for Preprints (arXiv, bio-arXiv)/template.tex` and `%`-commented draft lines 269–283 are excluded. The source tarball omits `figures/tikz_ex_preuve.pdf`, while the prose in Section 3.1 (line 297) completely specifies the incorrect-infeasibility mechanism formalized in `ProcedureWitnesses.lean`.
- **Formalized scope (Sections 2–4)**: Every mathematical formulation, algorithmic procedure, feasibility and optimality equivalence, worst-case step bound, battery-management property, and behavioral phenomenon in Sections 2, 3 (including Sections 3.1 and 3.2), and 4 (including Section 4.1).
- **Out of scope (Sections 5–6)**: Section 5 reports empirical Julia/JuMP/Gurobi benchmarks across 21,844,304 DARP and 2,370,243 e-ADARP routes, and Section 6 summarizes findings; neither contains formal mathematical theorems.
- **Namespace & shared foundation**: All paper declarations live inside `namespace Papers.arxiv_2211_07347` and build on the reusable fixed-sequence route timing and prefix-wait optimization framework in `PaperLib.Optimization.Scheduling.RouteTiming` (`Scheduling.*`).
- **Source discrepancies**: Minor formula and pseudocode discrepancies identified during formalization are cataloged with compiling counterexamples in `## Formalization Notes` and [`SourceErrata.lean`](Papers/arxiv_2211_07347/SourceErrata.lean).

## Module Overview

| Module | Source section | Contents |
|:--- |:--- |:--- |
| [`PaperLib/Optimization/Scheduling/RouteTiming.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/Scheduling/RouteTiming.lean) | Shared library | Fixed-sequence timing feasibility, earliest/latest start recurrences, waiting-time bijection `scheduleWaitEquiv`, prefix-wait polytope, dual potentials & complementary slackness, and greedy prefix-wait optimality (`O(m^2)`). |
| [`Papers/arxiv-2211.07347/SchedulingLP.lean`](Papers/arxiv_2211_07347/SchedulingLP.lean) | Section 2 | `(LP1)` and `(LP2)` formulations, time-window tightening, onboard load double-sum exchange, `(LP1)`/`(LP2)` feasibility and optimality equivalences (both unit-load and general load-weighted), greedy optimality when ride-time caps are non-binding, and concrete feasible/infeasible witnesses. |
| [`Papers/arxiv-2211.07347/SchedulingProcedure.lean`](Papers/arxiv_2211_07347/SchedulingProcedure.lean) | Section 3 (Algorithm 1) | Repaired step capacities (`rideTimeSlack`, `nodeTimeWindowCap`, `nodeStepCap`), base Algorithm 1 (`alg1Schedule`), `O(\bar{M}^2)` step bound (`alg1Schedule_steps_le`), feasibility soundness (`alg1Schedule_sound`), and completeness/optimality when ride-time constraints are non-binding. |
| [`Papers/arxiv-2211.07347/RecourseHeuristic.lean`](Papers/arxiv_2211_07347/RecourseHeuristic.lean) | Section 3.2 (Algorithm 2) | Tight ride-time pickup detection (`tightRidePickups`), suffix waiting-time reset (`zeroAfter`), recourse candidate search (`recourseStep`), bounded-restart integration (`darpScheduleWithRecourse`), `O(n \bar{M}^2)` step bound, soundness, and non-binding optimality. |
| [`Papers/arxiv-2211.07347/ProcedureWitnesses.lean`](Papers/arxiv_2211_07347/ProcedureWitnesses.lean) | Section 3 & Section 3.1 | Concrete 7-node, 3-request witnesses showing (1) base Algorithm 1 declaring incorrect infeasibility while one recourse restart recovers feasibility, and (2) base Algorithm 1 returning a feasible but strictly suboptimal schedule. |
| [`Papers/arxiv-2211.07347/RecourseWitness.lean`](Papers/arxiv_2211_07347/RecourseWitness.lean) | Section 3 & Section 3.2 | Concrete 9-node, 4-request witness where an `(LP2)`/`(LP1)`-feasible schedule exists yet `darpScheduleWithRecourse` at its unmodified default budget `maxRestarts = n = 4` fails (`some 8`), while 5 restarts succeed. |
| [`Papers/arxiv-2211.07347/BatteryManagement.lean`](Papers/arxiv_2211_07347/BatteryManagement.lean) | Section 4 (Algorithm 3) | e-ADARP battery feasibility (`IsBatteryFeasible`, `IsEADARPFeasible`), closed-form trajectory, empty-station shift invariance, repaired battery heuristic (`batteryManagementHeuristic`) and soundness, zero-/single-station optimality, and concrete 1-station feasible / 2-station suboptimal witnesses. |
| [`Papers/arxiv-2211.07347/SourceErrata.lean`](Papers/arxiv_2211_07347/SourceErrata.lean) | Sections 2–4 | Machine-checked counterexamples for every mathematical discrepancy cataloged in `## Formalization Notes`. |
| [`Papers/arxiv-2211.07347.lean`](Papers/arxiv_2211_07347/) | Entry point | Top-level umbrella re-exporting all seven paper modules. |

## Key Formalized Results

- **Section 2 — `(LP1)`/`(LP2)` Equivalence**: `isLP1Feasible_iff_tightened`, `onboardLoad_eq_sum_nodeLoad`, `sum_weightedExcessWait_eq`, `sum_unitExcessWait_eq`, `isLP1Feasible_scheduleOfWait_iff`, `isLP2Feasible_waitOfSchedule_iff`, `lp1_optimal_iff_lp2_optimal`, `lp1_unit_optimal_iff_lp2_optimal`, `minCumWait_last_le_sum_of_isLP2Feasible`, `greedyPrefixWait_lp2_optimal_of_rideTime_nonbinding`, `greedyPrefixWait_lp1_optimal_of_rideTime_nonbinding`.
- **Section 3 — Algorithm 1 & Recourse Heuristic**: `alg1Schedule_steps_le`, `alg1Schedule_sound`, `alg1Schedule_check_true_of_rideTime_unconstrained`, `alg1Schedule_lp2_optimal_of_rideTime_unconstrained`, `alg1Schedule_lp1_optimal_of_rideTime_unconstrained`, `recourseStep_preserves_inv`, `darpScheduleWithRecourse_steps_le`, `darpScheduleWithRecourse_sound`, `darpScheduleWithRecourse_lp2_optimal_of_rideTime_unconstrained`, `darpScheduleWithRecourse_lp1_optimal_of_rideTime_unconstrained`.
- **Section 3 — Behavioral Witnesses**: `alg1_incorrect_infeas_and_recourse_recovery_witness`, `alg1_suboptimal_feasible_witness`, `recourse_heuristic_incomplete_witness`.
- **Section 4 — e-ADARP Battery Management**: `batteryLevel_eq_trajectory_of_feasible`, `shiftFrom_preserves_isLP1Feasible`, `batteryManagementHeuristic_sound`, `isBatteryFeasible_empty_stations_iff`, `single_station_greedy_max_terminal_battery`, `isEADARPFeasible_singleton_terminal_le`, `eadarp_single_station_feasible_witness_fin5`, `eadarp_two_station_suboptimal_witness_fin5`.

## Build & Verification

```bash
lake build PaperLib.Optimization.Scheduling.RouteTiming 'Papers.arxiv_2211_07347'
lake exe runLinter --no-build PaperLib.Optimization.Scheduling.RouteTiming 'Papers.arxiv_2211_07347'
lake exe axioms --module 'Papers.arxiv_2211_07347'
```
