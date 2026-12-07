# Utility Driven Job Selection Problem on Road Networks (`arXiv:2207.07831`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, algorithms, correctness invariants, and
time/space complexity analysis in *Utility Driven Job Selection Problem on Road Networks*
(`arXiv:2207.07831`) by Mayank Singhal and Suman Banerjee, proved entirely under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

All five definitions (Road Network, Job, Earned Utility, Utility Driven Job Selection Problem,
and Priority of the Job), Algorithm 1 (Best First Search) and Theorem 1, Algorithm 2 (Nearest
Neighbor Search) in both linear-scan and sort-based selection variants, Theorem 2's `O(k)` space
bound, a formal quadratic counterexample refuting Theorem 2's literal `O(k log k)` running-time
claim together with sharp repaired running-time bounds, and Section 4's greedy non-monotonicity
observation are formalized. Section 4's empirical dataset benchmarks (ERD, MNR, OBR plots and
tables) are experimental evaluations outside formal theorem scope.

## Source & Attribution

- **Title**: *Utility Driven Job Selection Problem on Road Networks*
- **Author(s)**: Mayank Singhal, Suman Banerjee
- **Copyright**: Copyright © 2022 Mayank Singhal, Suman Banerjee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.07831v1 (`arXiv:2207.07831v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Reuse

The formalization builds directly on canonical upstream carriers and complexity abstractions:

- `SimpleGraph.WeightedGraph`, `SimpleGraph.walkLength`, `SimpleGraph.vertexDist`,
  `SimpleGraph.exists_isPath_walkLength_eq_vertexDist`, `SimpleGraph.vertexDist_pos_of_ne`,
  and `SimpleGraph.MetricGraph.exists_pos_le_dist_vertex` from
  `CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.Basic` for road networks
  and shortest-path travel costs.
- `Cslib.Algorithms.Lean.TimeM` (`Cslib.Algorithms.Lean.TimeM`) instantiated over the joint
  time/peak-space monoid `ResourceCost`.
- `Cslib.Algorithms.Lean.TimeM.mergeSort`, `mergeSort_sorted`, `mergeSort_perm`, and
  `mergeSort_time` (`Cslib.Algorithms.Lean.MergeSort.MergeSort`) for `O(k log k)` key sorting.
- `Cslib.CostIsBigO` (`CslibFrontier.Foundations.Analysis.Asymptotics.CostBound`) for
  univariate and multivariate asymptotic complexity bounds.

## Module Structure

- [Papers/arxiv_2207_07831.lean](Papers/arxiv_2207_07831/): Top-level re-export umbrella.
- [Defs.lean](Papers/arxiv_2207_07831/Defs.lean): Definitions 1–5, feasibility constraints, optimal job selection,
  job priority properties, `ResourceCost`, `mergeSortByKey`, and `Nat.clog 2`/`Real.log` helpers.
- [BestFirst.lean](Papers/arxiv_2207_07831/BestFirst.lean): Algorithm 1 (`bfsSelect`), correctness invariants, sharp
  budget/time-span transition bounds, and Theorem 1.
- [NearestNeighbor.lean](Papers/arxiv_2207_07831/NearestNeighbor.lean): Algorithm 2 in both linear-scan (`nnSelect`)
  and sort-based (`nnSelectSort`) variants, correctness invariants, Theorem 2's `O(k)` space
  bounds, and sharp repaired running-time bounds.
- [Counterexample.lean](Papers/arxiv_2207_07831/Counterexample.lean): Explicit `K_{k+1}` instance family
  (`nnCounterexample`) proving an `Ω(k^2)` lower bound on Algorithm 2 and refuting the literal
  `O(k log k)` running-time claim in Theorem 2.
- [Witnesses.lean](Papers/arxiv_2207_07831/Witnesses.lean): Non-degenerate 3-POI road-network non-vacuity witness and
  greedy non-monotonicity proofs for both algorithms.

## Source-to-Lean Correspondence

| Paper Item (`main.tex`, `arXiv:2207.07831v1`) | Lean Declaration(s) (`namespace Papers.arxiv_2207_07831`) |
| :--- | :--- |
| Definition 1: Road Network (`main.tex:81-83`) & Travel Cost `ℂ` (`main.tex:86-95`) | `RoadNetwork`, `travelCost`, `travelCost_comm`, `travelCost_pos_of_ne`, `exists_isPath_walkLength_eq_travelCost_of_not_adj` |
| Definition 2: Job (`main.tex:96-106`, label `Def:2`) & Temporal/Budget Constraints (`main.tex:108-112`) | `Job`, `Job.finishTime`, `Worker`, `ProblemInstance`, `SatisfiesTemporalConstraint`, `SatisfiesBudgetConstraint`, `IsFeasibleSequence`, `IsFeasibleSubset`, `IsWorkerFeasible`, `IsWorkerFeasible.finishTime_le_endTime` |
| Definition 3: Earned Utility (`main.tex:115-121`, label `Def:3`) | `earnedUtility`, `listEarnedUtility`, `earnedUtility_empty`, `earnedUtility_nonneg`, `earnedUtility_mono` |
| Definition 4: Utility Driven Job Selection Problem (`main.tex:123-137`, label `Def:4`) | `IsOptimalJobSelection`, `exists_optimal_job_selection`, `optimal_utility_mono` |
| Algorithm 1: Best First Search (`main.tex:186-243`, label `Algo:1`) | `bfsSelect`, `bfsSelect_correct`, `bfsSelect_workerFeasible`, `bfsSelect_feasible`, `bfsSelect_utility_eq` |
| Theorem 1: Time & Space of Algorithm 1 (`main.tex:245-247`, label `Ref:Th:1`) | `bfsSelect_time_le`, `bfsSelect_space_le`, `selected_jobs_le_min_budget_timespan`, `theorem1_bfs_time_isBigO_klogk`, `theorem1_bfs_time_isBigO`, `theorem1_bfs_space_isBigO` |
| Definition 5: Priority of the Job (`main.tex:256-261`, label `Ref:Priority`) | `jobPriority`, `jobPriority_denom_pos`, `jobPriority_pos`, `jobPriority_strictMono_utility`, `jobPriority_strictAnti_totalTime` |
| Algorithm 2: Nearest Neighbor Search (`main.tex:269-310`, label `Algo:2`) | `nnSelect`, `nnSelectSort`, `nnSelect_correct`, `nnSelect_feasible`, `nnSelectSort_correct`, `nnSelectSort_feasible` |
| Theorem 2: Time & Space of Algorithm 2 (`main.tex:314-316`, label `Th:2`) | Space (faithful): `theorem2_nn_space_isBigO`, `theorem2_nnSort_space_isBigO`. Disproof of literal `O(k log k)` time: `nnCounterexample`, `nnSelect_counterexample_time_ge`, `nnSelectSort_counterexample_time_ge`, `theorem2_nn_time_not_isBigO_klogk`, `theorem2_nnSort_time_not_isBigO_klogk`. Repaired time: `theorem2_nn_time_isBigO_iter_mul_k`, `theorem2_nn_time_isBigO_sq`, `theorem2_nnSort_time_isBigO_iter_mul_klogk`, `theorem2_nnSort_time_isBigO_sq_log`, `theorem2_nnSort_time_isBigO_klogk_of_bounded_iters` |
| Section 4 Key Observation 2 (`main.tex:358`) | `bfsSelect_not_monotone_in_jobs`, `nnSelect_not_monotone_in_jobs` |
| Non-vacuity witness | `nonvacuity_road_network_job_selection` |

## Formalization Notes

1. **Theorem 2 running-time discrepancy and repair (`main.tex:312-316`, `arXiv:2207.07831v1`):**
   In the analysis of Algorithm 2 (`main.tex:312`), the running-time expression appears truncated as
   `O(k log k + r(k+))`, and Theorem 2 (`main.tex:314-316`, label `Th:2`) states running time
   `O(k log k)` and space `O(k)`. Because Algorithm 2 recomputes priorities for all remaining jobs
   in `J` inside each `while`-loop iteration (`main.tex:280-282`, where priorities depend on the
   worker's moving POI), its worst-case running time is not `O(k log k)`. Specifically, on the
   explicit family `Papers.arxiv_2207_07831.nnCounterexample k` (the unit-weight complete road
   network `K_{k+1}` with `k` jobs at pairwise distinct POIs, positive utilities and priorities,
   unit durations, working interval `[0, 3k + 2]`, and budget `k + 1`), both variants execute `k`
   accepted iterations and incur at least `k * (k + 1)` elementary operations
   (`nnSelect_counterexample_time_ge`, `nnSelectSort_counterexample_time_ge`), refuting the
   literal `O(k log k)` bound (`theorem2_nn_time_not_isBigO_klogk`,
   `theorem2_nnSort_time_not_isBigO_klogk`). The `O(k)` space bound holds faithfully
   (`theorem2_nn_space_isBigO`, `theorem2_nnSort_space_isBigO`). We prove the sharp repaired
   running-time bounds: `O(k + m * k) ⊆ O(k^2)` for linear-scan priority selection
   (`theorem2_nn_time_isBigO_iter_mul_k`, `theorem2_nn_time_isBigO_sq`),
   `O(k log k + m * k log k) ⊆ O(k^2 log k)` for sort-based priority selection
   (`theorem2_nnSort_time_isBigO_iter_mul_klogk`, `theorem2_nnSort_time_isBigO_sq_log`), and
   recovery of `O(k log k)` when the iteration count `m` is bounded by a fixed constant `R`
   (`theorem2_nnSort_time_isBigO_klogk_of_bounded_iters`).

2. **Algorithm 1 and 2 pseudocode clarifications (`main.tex:179-244, 267-295`, `arXiv:2207.07831v1`):**
   To make Algorithms 1 and 2 total and guaranteed to satisfy the temporal, working-interval, and
   budget constraints of Sections 2–3, the formalization applies the standard intended readings
   where the pseudocode contains minor typographical or boundary omissions:
   - Loop termination guards include `J ≠ ∅` (preventing non-termination when no feasible job
     remains in `bfsFirstJob`, `bfsLoop`, `nnLoop`, or `nnLoopSort`), and accepted jobs in
     Algorithm 2 are removed from `J` so no job can be selected twice.
   - Worker ending time `Worker.endTime` (`w^f`, `main.tex:179, 188, 271, 283`) is enforced both
     in `IsWorkerFeasible` (requiring `j.finishTime ≤ w.endTime` for every selected job via
     `SatisfiesWorkerTemporal` and `IsWorkerFeasible.finishTime_le_endTime`) and in the candidate
     feasibility guards of `bfsFirstJob`, `bfsChooseBest` (called by `bfsLoop`), `nnLoop`, and
     `nnLoopSort`.
   - In Algorithm 1, Line 197's `v_x` is read as the worker's starting POI `v_p`, and Line 223's
     candidate filter checks temporal reachability, `j.finishTime ≤ w.endTime`, and remaining
     budget `ℂ(curPoi, v_j) ≤ remBudget` (ensuring `bfsSelect_workerFeasible` and
     `bfsSelect_feasible`).
   - In Algorithm 2, Line 282 uses the worker's current POI `previous` (matching `main.tex:267`),
     Line 283's typographical guard `T(previous, next) + (t_{j_x^s} - t_{j_x^s}) ≤ w^f` is
     formalized as the intended temporal reachability, working-interval (`j.finishTime ≤ w^f`),
     and remaining-budget feasibility check (`main.tex:267`), and Line 285's `U(v_j)` is read as
     `U(j_x)`.
   - In the transition-count argument of `main.tex:244`, `C_min` is taken over distinct POIs
     `u ≠ v` (since `ℂ(u, u) = 0`), and the time-span bound `Δ` scales by minimum job duration
     `d_min > 0` (`selected_jobs_le_min_budget_timespan`). Independently of these auxiliary
     transition bounds, Algorithm 1 runs unconditionally in `O(k log k)` time
     (`theorem1_bfs_time_isBigO_klogk`), which directly implies Theorem 1's stated bound
     `O(k log k + r * k + r * J_t)` (`theorem1_bfs_time_isBigO`).

3. **Travel-time oracle modeling (`main.tex:106, 244`, `arXiv:2207.07831v1`):**
   Section 2 introduces pairwise travel times `T(v_i, v_j)` without specifying a fixed algebraic
   relation to edge distances `ω` in `G` (and `main.tex:244` notes that pairwise travel costs and
   travel times are treated as inputs to the algorithms). Accordingly, `ProblemInstance.travelTime`
   is modeled as an arbitrary nonnegative oracle `V → V → ℝ` (`travelTime_nonneg`), decoupled from
   `SimpleGraph.vertexDist` on `ProblemInstance.network`. This makes all correctness invariants and
   complexity upper bounds strictly more general, while every witness (`Witnesses.lean`) and the
   Theorem 2 counterexample family (`nnCounterexample` in `Counterexample.lean`) instantiate
   `travelTime := travelCost network`, which agrees with shortest-path distance
   `SimpleGraph.vertexDist` on those geodesic road networks.

4. **Priority codomain clarification (`main.tex:255-261`, `arXiv:2207.07831v1`):**
   Definition 5 (`main.tex:259`) is well-defined with strictly positive denominator whenever
   travel times are nonnegative (`jobPriority_denom_pos`); its value is strictly positive
   (`main.tex:255`) under the net-profit condition `ℂ(v, v_j) < U(j)` (`jobPriority_pos`).
