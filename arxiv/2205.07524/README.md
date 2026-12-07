# A Two-Phase Method for Production Planning and Machine Speed Optimization Problem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mustafa Kaan Topaloglu and Banu Kabakulak, *A Two-Phase Method for
Production Planning and Machine Speed Optimization Problem* (`arXiv:2205.07524v1`).

## Formalization Notes

All discrepancies below refer to the compiled LaTeX source `main.tex`
of Mustafa Kaan Topaloglu and Banu Kabakulak, *A Two-Phase Method for Production Planning and
Machine Speed Optimization Problem* (`arXiv:2205.07524v1`). Each item is a minor, repairable
formulation discrepancy in the compiled text; concrete counterexamples on the paper's own Turkish
felt factory carrier (`feltLSMSParams`, `feltBenchmarkParams`) are proved under standard Lean
axioms in `Papers/arxiv_2205_07524/SourceDiscrepancies.lean`, and all downstream claims are proved
under the sharp amended formulations.

### 1. Horizon-Sum Chemical Flow Constraint (4) vs. Zero-WIP Crane Transfer

* **Source location**: `main.tex:296` (Equation (4),
  ), `main.tex:320` (zero-WIP transfer explanation between PL1 and PL2),
  `main.tex:475, 477, 542` (claim that PL2 always operates at $v_{2t} = 26.6$), and
  `main.tex:548, 599` (claim that surpassing single-period PL1 capacity $m_t / v_1^{\min}$
  requires accumulated WIP).
* **Note**: The compiled Equation (4) sums production across the entire planning horizon:
  $$\sum_{t \in \mathbf{T}} y_{i1t} = \sum_{t \in \mathbf{T}} y_{i2t} \qquad \forall i \in \{3, 4\}.$$
  However, `main.tex:320` explains that products cannot be stored as WIP between PL1 and PL2 because
  they are carried directly by crane, which mathematically corresponds to per-period balance
  $y_{i1t} = y_{i2t}$ for every $t \in \mathbf{T}$. Under the literal horizon-sum constraint (4),
  PL2 can produce chemical products in period $0$ before PL1 has produced them, and can process
  more units in a single period than PL1's single-period maximum $m_t / v_1^{\min}$.
* **Formal counterexamples (`SourceDiscrepancies.lean`)**:
  On the concrete 3-period felt factory instance `discrepancy1Params` (`cap = .low`, `inv = .low`,
  zero initial WIP), `discrepancy1Solution` satisfies every literal LSMS constraint (2)–(11)
  (`IsLSMSFeasible`):
  * `Papers.arxiv_2205_07524.exists_lsmsFeasible_pl2_before_pl1_and_surpass`: in period $0$, PL1
    produces $0$ units while PL2 outputs $25$ finished units of chemical cylinder ($> 12.6 =
    m_0 / v_1^{\min}$) with zero prior WIP inventory.
  * `Papers.arxiv_2205_07524.exists_lsmsFeasible_felt_pl2_sp2OptimalSpeed_lt`: for the same
    feasible schedule, the $\text{SP}_2$-optimal unit processing time on PL2 in period $0$ is
    $630 / 25 = 25.2 < 26.6 = v_2^{\max}$.
* **Formalization**: `SatisfiesPerPeriodChemicalFlow` and `IsLSMSFeasiblePerPeriod`
  (`Papers/arxiv_2205_07524/LSMSModel.lean`) enforce $y_{i1t} = y_{i2t}$ for each $i \in \{3, 4\}$
  and each $t \in \mathbf{T}$, matching `main.tex:320`. Under `IsLSMSFeasiblePerPeriod`, both
  `pl2_load_le_pl1_load`, `felt_pl2_sp2OptimalSpeed_eq` ($v_{2t}^* = 26.6$), and
  `felt_finished_output_surpass_requires_prior_wip` hold unconditionally without extra ad-hoc
  hypotheses (`Papers/arxiv_2205_07524/ComputationalScenarios.lean`). Both the literal (`IsLSMSFeasible`)
  and per-period (`IsLSMSFeasiblePerPeriod`) feasible regions are proved non-convex on
  `feltBenchmarkParams`.

### 2. Omitted Constraints (3) and (11) in the Compiled $\text{SP}_1$ and $\text{SP}_2$ Displays

* **Source location**: `main.tex:350-351` ($\text{SP}_1$
  constraint list) and `main.tex:360-364` ($\text{SP}_2$ constraint list).
* **Note**: The compiled $\text{SP}_1$ display lists constraints `(13), (4)–(7), (9)–(10)`
  (omitting route-gating Equation (3)  and zero-cylinder-WIP Equation (11)
  ), and the compiled $\text{SP}_2$ display lists constraints `(15)–(18), (8)–(10)`
  (omitting Equation (11) ). Without (3) and (11), $\text{SP}_1$ permits positive
  production on unrouted `(product, machine)` pairs and positive cylinder WIP, producing schedules
  infeasible for the full LSMS model; without (11), $\text{SP}_2$ permits arbitrary feasible
  cylinder WIP values, violating LSMS feasibility and breaking uniqueness of $\text{SP}_2$'s
  inventory trajectories.
* **Formal counterexamples (`SourceDiscrepancies.lean`)**:
  On the concrete $T = 10$ felt factory benchmark `feltBenchmarkParams`:
  * `Papers.arxiv_2205_07524.exists_sp1Literal_not_lsmsFeasible`: exhibits a point satisfying
    `IsSP1FeasibleLiteral` that violates both Equation (3) ($y_{1,2,0} = 1 > 0$) and Equation (11)
    ($u_{1,0} = 1 \ne 0$), and is therefore infeasible for `IsLSMSFeasible`.
  * `Papers.arxiv_2205_07524.exists_sp2Literal_not_unique_and_violates_nowip`: exhibits two
    points satisfying `IsSP2FeasibleLiteral` with identical speeds $v$ and end-item inventories
    $s$ but distinct WIP inventories ($u_{1,0} = 0$ vs. $u_{1,0} = 1$), breaking inventory
    uniqueness and violating `IsLSMSFeasible`.
* **Formalization**: `Subproblems.lean` formalizes both the literal compiled predicates
  (`IsSP1FeasibleLiteral`, `IsSP2FeasibleLiteral`) and the repaired subproblem formulations
  (`IsSP1Feasible`, adding Equations (3) and (11); `IsSP2Feasible`, adding Equation (11)). Under
  the amended definitions, $\text{SP}_1$ and $\text{SP}_2$ are exact coordinate projections of
  the full LSMS model (`isLSMSFeasible_iff_sp1_and_speedBounds`, `isLSMSFeasible_iff_sp1_and_sp2`),
  $\text{SP}_2$ inventories are uniquely determined (`sp2_inventories_unique`), both subproblems
  admit global LP minimizers (`exists_isMinOn_sp1Objective`, `exists_isMinOn_sp2Objective`), and
  every $\text{SP}_1 \to \text{SP}_2$ cycle preserves LSMS feasibility with monotone objective
  descent (`twoPhase_cycle_objective_le`).

### 3. Inverted Termination Flag in Algorithm 1 Pseudocode

* **Source location**: `main.tex:374, 386, 388, 395-400`
  (Algorithm 1, *Two-Phase*).
* **Note**: The compiled pseudocode initializes `loop ← true` (Step 0), loops
  `While loop ← true` (Step 2), sets `condition ← true` when $(y, v, s, u)$ changes and
  `condition ← false` otherwise (Steps 9–11), and then continues when `condition ← false`
  (Step 13) while setting `loop ← false` when `condition ← true` (Step 14). Literally executed,
  this branch halts the loop after the very first iteration in which the solution changes, and
  keeps `loop = true` (looping indefinitely) once consecutive iterations produce identical
  solutions.
* **Formal verification (`SourceDiscrepancies.lean`, `TwoPhaseHeuristic.lean`)**:
  `algorithm1LiteralLoopNext` models the compiled Steps 9–15 update of `loop`, and
  * `Papers.arxiv_2205_07524.algorithm1LiteralLoopNext_fixedPoint_continues` proves
    `algorithm1LiteralLoopNext false = true` (continues at a fixed point),
  * `Papers.arxiv_2205_07524.algorithm1LiteralLoopNext_changed_halts` proves
    `algorithm1LiteralLoopNext true = false` (halts upon change).
* **Formalization**: `twoPhaseIter` and `twoPhaseRun` (`Papers/arxiv_2205_07524/TwoPhaseHeuristic.lean`)
  implement the intended stopping rule (halt immediately when `next = prev` or when the iteration
  limit `Tmax` is reached), satisfying `twoPhaseIter_eq_of_fixedPoint`,
  `twoPhaseIter_feasible_and_objective_le`, `twoPhaseCycles_le`, and the
  $\mathcal{O}((\mathrm{SP}_1 + \mathrm{SP}_2) T_{\max})$ work bound `isBigO_twoPhaseCost`.

## Source & Attribution

- **Title**: *A Two-Phase Method for Production Planning and Machine Speed Optimization Problem*
- **Author(s)**: Mustafa Kaan Topaloglu, Banu Kabakulak
- **Copyright**: Copyright © 2022 Mustafa Kaan Topaloglu, Banu Kabakulak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.07524 (`arXiv:2205.07524v1`); arXiv cs.CE (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, model formulations, Lemma 1, the $\text{SP}_1$/$\text{SP}_2$ linear
programming decomposition, Algorithm 1 analysis, and the analytical scenario/bottleneck results of
`arXiv:2205.07524v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with three minor repairable source discrepancies documented with concrete
counterexamples and adjusted formulations in `## Formalization Notes` and `SourceDiscrepancies.lean`. Empirical CPLEX
benchmark measurements, runtime tables (Table 5), and solver experiment plots (Figures 4–10) in
Section 4 are computational outputs rather than mathematical claims and are not formalized.

1. **Felt Flow-Shop Routing and Parameters (Section 2)**:
   The four product types $\mathbf{I} = \{1, 2, 3, 4\}$ (Non-Chemical Cylinder, Non-Chemical
   Plaque, Chemical Cylinder, Chemical Plaque) and three machines $\mathbf{M} = \{1, 2, 3\}$
   (Production Line 1, Production Line 2, Cutting Machine), the binary production route matrix
   $\mathbf{A}_{im}$, the production sequence matrix $\mathbf{P}_i$, the terminal machine map
   $m^*(i)$, and the planning-horizon parameter structure `LSMSParams T`.
2. **Lot Sizing and Machine Speed (LSMS) Nonlinear Model and Non-Convexity (Section 3.1)**:
   The decision variable structure `LSMSSolution T`, the linear objective function (1)
   (`lsmsObjective`, `lsmsObjectiveLinear`), constraints (2)–(11) (`IsLSMSFeasible`,
   `lsmsFeasibleSet`) alongside the repaired per-period chemical flow formulation
   (`IsLSMSFeasiblePerPeriod`, `lsmsPerPeriodFeasibleSet`), route gating and horizon-wide
   production and inventory conservation laws (`sum_production_eq_totalDemand_mul_routeMatrix`),
   and Lemma 1 proving non-linearity (non-affinity) and non-convexity of the bilinear capacity
   constraint $\sum_{i \in \mathbf{I}} y_{imt} v_{mt} \le m_t$ and non-convexity of both LSMS
   feasible regions.
3. **Two-Phase Linear Programming Decomposition and Algorithm 1 (Section 3.2)**:
   Subproblem 1 ($\text{SP}_1$, Equations (12)–(13)) with fixed unit processing times
   $\hat{v}_{mt}$ and Subproblem 2 ($\text{SP}_2$, Equations (14)–(18)) with fixed production
   quantities $\hat{y}_{imt}$ (recording both literal compiled displays and the repaired
   constraint sets adding Equations (3) and (11)), explicit linear/affine maps for objectives and
   capacity constraints, polyhedral convexity, compactness, and Weierstrass LP minimizer existence
   (`exists_isMinOn_sp1Objective`, `exists_isMinOn_sp2Objective`), uniqueness of $\text{SP}_2$
   inventory trajectories (`sp2_inventories_unique`), the closed-form global optimizer
   $v_{mt}^* = \min\left(v_m^{\max}, m_t / \sum_{i \in \mathbf{I}} \hat{y}_{imt}\right)$ for
   $\text{SP}_2$, monotone objective descent across each $\text{SP}_1 \to \text{SP}_2$ cycle and
   multi-iteration runs (`twoPhase_cycle_objective_le`, `twoPhaseIter_feasible_and_objective_le`),
   and the $\mathcal{O}((\mathrm{SP}_1 + \mathrm{SP}_2) T_{\max})$ iteration complexity bound
   (`twoPhaseCost_le`, `isBigO_twoPhaseCost`).
4. **Factory Computational Parameters, Bottleneck Analysis, and JIT Schedules (Section 4)**:
   The concrete Turkish felt factory parameters from Tables 3 and 4 across the 270-instance
   scenario grid (`totalScenarioInstances_eq`), constancy of Cutting Machine processing time
   $v_{3t} = 80$ min/unit, per-period PL2 load dominance (`pl2_load_le_pl1_load`) and
   $\text{SP}_2$-optimality of $v_{2t}^* = 26.6$ min/unit on PL2 (`felt_pl2_sp2OptimalSpeed_eq`),
   maximum single-period PL1 output bounds $\{12.6, 14.4, 16.2\}$ units and the prior-WIP
   requirement for finished goods output to surpass those bounds
   (`felt_finished_output_surpass_requires_prior_wip`), strict cost preference for WIP over
   end-item inventory on plaque products, demand–speed antitonicity and daily capacity
   monotonicity, Just-In-Time (JIT) zero-inventory feasibility and $\text{SP}_1$/$\text{SP}_2$
   global optimality (`isLSMSFeasiblePerPeriod_jitSolution`, `sp1Objective_jitSolution_le`,
   `sp2Objective_jitSolution_le`), a concrete Two-Phase heuristic fixed-point witness on
   `feltBenchmarkParams` (`feltBenchmark_twoPhase_jit_fixedPoint`), and non-convexity of both
   LSMS feasible regions on `feltBenchmarkParams`.
5. **Source Discrepancies and Concrete Counterexamples (`## Formalization Notes`)**:
   Three repairable discrepancies in the compiled source (`arXiv:2205.07524v1`) — horizon-sum
   Equation (4) vs. zero-WIP crane transfer, omitted Equations (3) and (11) in compiled
   $\text{SP}_1$/$\text{SP}_2$ displays, and the inverted termination flag in Algorithm 1 — are
   witnessed by concrete counterexamples on the felt factory carrier in `SourceDiscrepancies.lean`
   and documented in `## Formalization Notes`.

## Module Structure

| Paper Section | Lean Module | Main Contents |
|:--- |:--- |:--- |
| Section 2 (Figures 1–2, Table 1) | `Papers/arxiv_2205_07524/ProblemDefinition.lean` | `ProductIdx`, `MachineIdx`, `routeMatrix`, `sequenceMatrix`, `lastMachine`, `LSMSParams`, `totalDemand`, `periodDemand` |
| Section 3.1 (Table 2, Eqs. (1)–(11), Lemma 1) | `Papers/arxiv_2205_07524/LSMSModel.lean` | `LSMSSolution`, `lsmsObjective`, `lsmsObjectiveLinear`, `IsLSMSFeasible`, `IsLSMSFeasiblePerPeriod`, `sum_production_eq_totalDemand_mul_routeMatrix`, `not_convexOn_lsmsCapacityLoad_nonneg`, `not_exists_affineMap_lsmsCapacityLoad`, `not_convex_capacitySublevelSet`, `not_convex_lsmsFeasibleSet_of_tight_pair` |
| Section 3.2 (Eqs. (12)–(18), $\text{SP}_1$ & $\text{SP}_2$) | `Papers/arxiv_2205_07524/Subproblems.lean` | `IsSP1FeasibleLiteral`, `IsSP1Feasible`, `sp1CapacityLinear`, `sp1ObjectiveAffine`, `convex_sp1FeasibleSet`, `exists_isMinOn_sp1Objective`, `IsSP2FeasibleLiteral`, `IsSP2Feasible`, `sp2CapacityLinear`, `sp2ObjectiveAffine`, `sp2_inventories_unique`, `sp2OptimalSpeed`, `sp2Objective_sp2OptimalSpeed_le`, `exists_isMinOn_sp2Objective`, `isLSMSFeasible_iff_sp1_and_sp2` |
| Section 3.2 (Algorithm 1, Fig. 3, Complexity) | `Papers/arxiv_2205_07524/TwoPhaseHeuristic.lean` | `twoPhase_cycle_objective_le`, `initialSpeed`, `twoPhaseStep`, `twoPhaseIter`, `twoPhaseRun`, `twoPhaseIter_feasible_and_objective_le`, `twoPhaseCycles_le`, `twoPhaseCost_le`, `isBigO_twoPhaseCost`, `algorithm1LiteralLoopNext` |
| Section 4 (Tables 3–4, Sections 4.1–4.3) | `Papers/arxiv_2205_07524/ComputationalScenarios.lean` | `feltLSMSParams`, `totalScenarioInstances_eq`, `felt_cm_speed_eq_eighty`, `pl2_load_le_pl1_load`, `felt_pl2_sp2OptimalSpeed_eq`, `maxSinglePeriodPL1Output`, `felt_finished_output_surpass_requires_prior_wip`, `felt_wip_carryingCost_lt_end_carryingCost`, `jitSolution`, `isLSMSFeasiblePerPeriod_jitSolution`, `sp1Objective_jitSolution_le`, `feltBenchmark_twoPhase_jit_fixedPoint`, `not_convex_lsmsPerPeriodFeasibleSet_feltBenchmark` |
| Source Discrepancies (`## Formalization Notes`) | `Papers/arxiv_2205_07524/SourceDiscrepancies.lean` | `exists_lsmsFeasible_pl2_before_pl1_and_surpass`, `exists_lsmsFeasible_felt_pl2_sp2OptimalSpeed_lt`, `exists_sp1Literal_not_lsmsFeasible`, `exists_sp2Literal_not_unique_and_violates_nowip`, `algorithm1LiteralLoopNext_fixedPoint_continues`, `algorithm1LiteralLoopNext_changed_halts` |
