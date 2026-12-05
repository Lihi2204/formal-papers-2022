# Formalization of `arXiv:2207.11879v1` (Faiz, Vogiatzis, and Noor-E-Alam)

Lean 4 formalization of the robust two-echelon truck-and-drone humanitarian logistics optimization
framework in *A Robust Optimization Framework for Two-Echelon Vehicle and UAV Routing for
Post-Disaster Humanitarian Logistics Operations* (`arXiv:2207.11879v1`). Verified in Lean with
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record typographical and formulation discrepancies observed while formalizing
Tasnim Ibn Faiz, Chrysafis Vogiatzis, and Md. Noor-E-Alam, *A Robust Optimization Framework for
Two-Echelon Vehicle and UAV Routing for Post-Disaster Humanitarian Logistics Operations*
(`arXiv:2207.11879v1`, compiled source `Paper.tex` strictly
before `\end{document}`). Each discrepancy is accompanied by its exact source location, a compiling
Lean 4 counterexample or structural witness, and the formulation adopted in the Lean modules.

---

### 1. Free-Index Typo in the Fleet-Count Constraint (Eq. (1b))

- **Source location**: `Paper.tex`, Section 3.2, line 756, Eq. (1b) (`arXiv:2207.11879v1`).
- **Note**: The constraint is typeset as
  $$\sum_{j \in V : (0,j) \in E^t} x_{ij} \le m^t,$$
  with a free index `i` in `x_{ij}` rather than `x_{0j}`. The accompanying prose on line 790 states
  that constraints (1b) limit the maximum number of trucks departing the depot.
- **Lean witness**: `Papers.arxiv_2207_11879.exists_literal_number_of_trucks_free_index_gap` in
  `Papers/arxiv_2207_11879/MainProblem.lean` exhibits a valid graph and binary flow vector `x` with
  `m^t = 1` where two trucks leave the depot (`∑_{j:(0,j) ∈ E^t} x_{0j} = 2 > 1`) while the
  literal expression with `i = satNode 1` evaluates to `0 ≤ 1`.
- **Amended formalization**: `SatisfiesMainLinearConstraints` uses `x_{0j}` over
  `{j | (depotNode, j) ∈ inst.truckArcs}`.

---

### 2. Cyclic Return-Arc Timing Wrap-Around in R-RMP (Eqs. (1d)–(1e))

- **Source location**: `Paper.tex`, Section 3.2, lines 760–762, Eqs. (1d)–(1e) (`arXiv:2207.11879v1`).
- **Note**: The arrival-time constraints `T_j ≥ T_i + Δ_i + τ_{ij}^t - M(1 - x_{ij})` and
  `T_j ≤ T_i + Δ_i + τ_{ij}^t + M(1 - x_{ij})` are quantified over all `(i, j) ∈ E^t`, while
  depot departure starts at `T_0 = 0, Δ_0 = 0` and trucks return to `0` at the end of a tour.
  Without either duplicating the depot into separate source/sink nodes `0^+` and `0^-` or
  excluding arcs returning to `0` (`j ≠ 0`), any nonempty cycle `0 → s → 0` with `τ^t > 0`
  yields `0 < τ_{0s}^t + Δ_s + τ_{s0}^t ≤ 0`.
- **Lean witness**: `Papers.arxiv_2207_11879.not_feasible_truck_return_under_literal_all_arc_timing` in
  `Papers/arxiv_2207_11879/MainProblem.lean`.
- **Amended formalization**: `SatisfiesMainLinearConstraints` imposes (1d)–(1e)
  on non-depot target arcs `e ∈ inst.truckArcs` with `e.2 ≠ depotNode` (equivalently splitting `0`
  into origin `0^+` and sink `0^-`).

---

### 3. Return-Arc and Subscript Discrepancies in Reduced Cost `RC_{sℓ}`

- **Source location**: `Paper.tex`, Section 3.3, line 799 (`arXiv:2207.11879v1`).
- **Note**: The displayed reduced-cost objective
  $$RC_{s\ell} = -\theta_s - \phi_{s\ell} - \sum_{j \in C_s} \sum_{(i,j) \in E_s^d} v_{ij}^{s\ell} (\xi_{sj} + \rho_{s\ell}\tau_{ij}^d) - \sum_{j \in C_s} \alpha_{sj} \Bigl(t_j^{s\ell} + M \sum_{(i,j) \in E_s^d} v_{ij}^{s\ell}\Bigr) - \sum_{\omega \in \Omega'} \sum_{j \in C_s} \beta_j^\omega p_j^{\omega s\ell}$$
  (a) restricts the `ρ_{sℓ} τ_{ij}^d` duration sum to arcs entering communities `j ∈ C_s`, omitting
  the return arc `(i, s) ∈ E_s^d` back to satellite `s` (whose time enters `\Pi_{sp}^d` in
  (1h) and (2b)), and (b) writes `\xi_{sj}` and `\alpha_{sj}`
  for `\xi_j` and `\alpha_{sj}` (matching Section 3.2 line 792, `\xi_c` has no `s` index).
- **Lean witness**: `Papers.arxiv_2207_11879.exists_literalPricingReducedCost_ne_routeReducedCost` in
  `Papers/arxiv_2207_11879/Pricing.lean` constructs a feasible 1-community drone tour `s → c → s`
  satisfying all standing assumptions (`HasNonnegParams`, `IsCoveringSatellites`,
  `IsRegionPartition`) where `literalPricingReducedCost = 2 ≠ 4 = routeReducedCost`.
- **Amended formalization**: `pricingReducedCost` multiplies `duals.rho s l` by the full tour
  duration `pricingDuration` (matching `routeReducedCost` identically in
  `IsFeasiblePricing.routeReducedCost_toDroneRoute_eq`).

---

### 4. Summation Index Typo in Pricing Constraint (Eq. (2c))

- **Source location**: `Paper.tex`, Section 3.3, line 809, Eq. (2c) (`arXiv:2207.11879v1`).
- **Note**: The constraint is printed as `\sum_{(i,j) \in E_s^d} v_{sj}^{s\ell} \le 1` (using
  `(i, j)` as the summation variable while indexing `v_{sj}^{s\ell}` by fixed `s`), which counts
  each outgoing arc `(s, j)` once for every arc `(i, j) ∈ E_s^d` sharing destination `j`.
- **Lean witness**: `Papers.arxiv_2207_11879.exists_literal_pricing_at_most_one_route_double_count` in
  `Papers/arxiv_2207_11879/Pricing.lean` constructs a valid single-tour solution `s → c₀ → s`
  whose true out-degree from `s` is `1`, while the literal sum `\sum_{e \in E_s^d} v_{s, e.2}`
  evaluates to `2 > 1`.
- **Amended formalization**: `IsFeasiblePricing` constrains `pricingOutDeg arcs sol (satNode s) ≤ 1`,
  summing over `k` with `(satNode s, k) ∈ arcs`.

---

### 5. Cyclic Return-Arc Timing Wrap-Around in Pricing (Eqs. (2f)–(2g))

- **Source location**: `Paper.tex`, Section 3.3, lines 814–817, Eqs. (2f)–(2g) (`arXiv:2207.11879v1`).
- **Note**: Analogously to Item 2, `t_s^{sℓ}` represents the departure time (`0`) at satellite
  `s`, yet constraints (2f)–(2g) are stated over all
  `(i, j) ∈ E_s^d` including return arcs `(j, s)` back to `s`, forcing `0 < τ_{sc}^d + τ_{cs}^d ≤ 0`
  on any closed tour. (Line 797 explicitly describes `t_s^{sℓ}` as the return time when `j = s`,
  which requires either separating `s^+` from `s^-` or omitting `j = s` from the big-$M$ recurrence.)
- **Lean witness**: `Papers.arxiv_2207_11879.not_feasible_pricing_return_under_literal_all_arc_timing` in
  `Papers/arxiv_2207_11879/Pricing.lean`.
- **Amended formalization**: `IsFeasiblePricing` applies (2f)–(2g)
  on arcs with `e.2 ≠ satNode s`, while `pricingDuration` retains full closed-tour travel times.

---

### 6. Omitted `y_c` Factor in Bilevel Constraint (Eq. (4b))

- **Source location**: `Paper.tex`, Section 3.4, line 861, Eq. (4b) (`arXiv:2207.11879v1`).
- **Note**: Line 858 defines `\tilde{Q}_c = \overline{Q}_c + y_c \hat{Q}_c`, and the
  single-level dualized MILP (5) on line 870 correctly uses `\overline{Q}_c \pi_c +
  \delta_c \hat{Q}_c` (corresponding to `\tilde{Q}_c`), but line 861 prints the intermediate bilevel
  constraint as `R_c + \sum_{s,\ell} \Psi_c^{s\ell} \ge \overline{Q}_c + \hat{Q}_c`, omitting the
  factor `y_c` on `\hat{Q}_c`.
- **Lean witness**: `Papers.arxiv_2207_11879.exists_literal_dualize_this_strictly_gt_bilevelOpt` in
  `Papers/arxiv_2207_11879/ScenarioGeneration.lean` constructs a 2-community instance with budget
  `Γ = 1` where `bilevelRecourseOpt = 20 < 40 = literalDualizeThisValue`.
- **Amended formalization**: `bilevelRecourseOpt` uses `demandOfBinary inst y c = \overline{Q}_c + y_c \hat{Q}_c`,
  matching (5) exactly (`scenarioGen_exact_reformulation`).

---

### 7. Reduced-Cost Sign Reversal and Lower-Bound Heuristic Note in C&CG Steps 3–5

- **Source location**: `Paper.tex`, Section 3.5, lines 903–907 (`arXiv:2207.11879v1`).
- **Note**:
  1. Line 903 (Step 3) states that routes with `RC_{sℓ} ≥ 0` are added to R-RMP, whereas line 905
     (Step 4) states that optimality holds if `RC_{sℓ} ≥ 0` for all `(s, ℓ)` and that columns with
     `RC_{\hat{s}\hat{\ell}} < 0` cause a return to Step 2. Since pricing (2a)
     minimizes `RC_{sℓ}`, improving columns satisfy `RC_{sℓ} < 0`.
  2. Line 907 (Step 5) assigns the Relax-and-Fix heuristic objective value directly as `LB` for C&CG
     termination (`UB - LB ≤ ε`). Because Relax-and-Fix fixes Stage-1 binary truck decisions before
     restoring drone integrality, a suboptimal Relax-and-Fix solution yields an *upper* bound on the
     R-RMP minimum and can exceed the true global robust optimum.
- **Lean witnesses**: `Papers.arxiv_2207_11879.step3_step4_sign_contradiction` and
  `Papers.arxiv_2207_11879.exists_relaxFix_strictly_gt_opt_and_gap` in `Papers/arxiv_2207_11879/Algorithm.lean`.
- **Amended formalization**: Exact lower-bound validity is proved for exact R-RMP optimization
  (`rrMP_lowerBound_le_fullRobustObj`), while heuristic Relax-and-Fix is proved feasible
  (`IsRelaxFixStage2Main.isFeasibleMain`).

---

### 8. Sample-Size vs. Fractional-Mean Discrepancy in Section 4.2 / Table 1

- **Source location**: `Paper.tex`, Section 4.2, lines 945, 952, 959 (caption), and Table 1,
  lines 965–979 (`arXiv:2207.11879v1`).
- **Note**: The text (lines 945, 952) and Table 1 caption (line 959) report that each table
  entry summarizes **5** random experiments (`5 different runs`). However, the integer-count
  `# Scenarios` column reports means such as `4.33`, `4.17`, `3.17`, `3.33` (and standard deviations
  such as `0.37`, `0.47`, `0.69`, `0.75`), whose fractional parts are multiples of `1/6` (`26/6`,
  `25/6`, `19/6`, `20/6`), consistent with 6 runs rather than 5 (`k / 5` only has decimal endings
  `.00, .20, .40, .60, .80`).
- **Lean witness**: `Papers.arxiv_2207_11879.table1_row0_scenariosMean_not_mean_of_five_ints` in
  `Papers/arxiv_2207_11879/Results.lean` proves `∀ s : ℕ, |(s : ℝ) / 5 - 4.33| ≥ 0.07`.

## Source & Attribution

- **Title**: A Robust Optimization Framework for Two-Echelon Vehicle and UAV Routing for
  Post-Disaster Humanitarian Logistics Operations
- **Authors**: Tasnim Ibn Faiz, Chrysafis Vogiatzis, Md. Noor-E-Alam
- **Source**: [arXiv:2207.11879v1](https://arxiv.org/abs/2207.11879) (`arXiv:2207.11879`, 2022)
- **Copyright**: Copyright © 2022 Tasnim Ibn Faiz, Chrysafis Vogiatzis, and Md. Noor-E-Alam
  (retained by the original authors under the Creative Commons license).
- **License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/)
  ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode)). Provided without
  warranty (see Section 5 of CC BY 4.0).
- **Adaptation Notice**: The Lean 4 formalization modules in `Papers/arxiv_2207_11879/` and
  `Papers/arxiv_2207_11879.lean`, together with this `README.md`, are an
  AI-generated formalization adapted from the source preprint. No endorsement by the original authors
  is implied.

## Mathematical Scope

This formalization covers all mathematical models, exact reformulations, LP duality theorems,
algorithmic convergence/optimality properties, and Puerto Rico case-study specifications in
compiled `arXiv:2207.11879v1` (`Paper.tex`, up to `\end{document}`):

- **Two-Echelon Routing Foundations (Section 2.1, Section 3.1)**:
  Definition 1 (`2EVRP`), exact single-satellite reduction from the classical Vehicle Routing Problem
  (`singleSatelliteVRP_embedding_feasible_and_cost`), disjoint network node type
  `Unit ⊕ S ⊕ C`, R-2EVRP-UAV parameter bundle (`Instance`), pre-generated drone routes
  (`DroneRoute`), and geographical region partitions (`IsRegionPartition`, `sum_eq_sum_regionComm`).
- **Robust Restricted Main Problem R-RMP (Section 3.2)**:
  Complete mixed-integer linear constraint system (`SatisfiesMainLinearConstraints`,
  `IsFeasibleMain`), LP relaxation (`IsRelaxedMain`), two-stage Relax-and-Fix subproblems
  (`IsRelaxFixStage1Main`, `IsRelaxFixStage2Main`), bridge to `Optimization.MixedBinaryProgram`
  (`toMixedBinaryProgram`, `isFeasibleMain_of_isRelaxFixTrajectory`), complete recourse
  (`isFeasibleMain_trivialUnreached`), scenario/column monotonicity (`IsFeasibleMain.extendRoutes`,
  `IsFeasibleMain.of_scenarios_subset`), R-RMP dual multipliers (`MainDualVars`), and exact column
  reduced-cost Lagrangian identity (`sum_z_mul_routeReducedCost`).
- **Drone Route Pricing Subproblem & Community Elimination (Section 3.3)**:
  Pricing MILP (`PricingSolution`, `IsFeasiblePricing`), extracted R-RMP column consistency
  (`PricingSolution.toDroneRoute`, `IsFeasiblePricing.routeReducedCost_toDroneRoute_eq`), route
  flow conservation (`IsFeasiblePricing.outDeg_eq_inDeg_at_sat`), arrival timing, capacity bounds,
  and sequential community-elimination heuristic (`remainingCommunities`, pairwise disjointness, and
  finite termination bound `card_remainingCommunities_bound`).
- **Worst-Case Scenario Generation & Exact McCormick MILP (Section 3.4)**:
  Regional budgeted uncertainty set $\mathcal{U}_Q$ (`IsBudgetFeasible`, `uncertaintySet`)
  bridged to `Optimization.budgetedUncertaintySet`, closed-form inner recourse minimization and
  strong LP duality (`sInf_innerRecourse_eq`, `inner_strong_duality`), exact McCormick
  binary-bilinear linearization (`mccormick_binary_exact`), and exact equivalence of the linearized
  MILP (5) with the bilevel recourse value $OPT(\Gamma_Q)$
  (`scenarioGen_exact_reformulation`).
- **Column-and-Constraint Generation Framework (Section 3.5)**:
  Step-by-step bounding and convergence guarantees (`rrMP_lowerBound_le_fullRobustObj`,
  `optRobustObj_le_ccgUpperBoundUpdate`, `ccg_eps_optimal_of_termination`,
  `ccg_relativeOptimalityGap_le`), strict scenario separation (`ccg_new_scenario_not_mem`), and
  finite termination over the discrete uncertainty set (`ccg_finite_termination`). Note that as in
  the source preprint, the Section 3.3 community-elimination heuristic and Section 3.5 Relax-and-Fix
  heuristic guarantee feasibility and finite termination rather than global optimality
  (`exists_relaxFix_strictly_gt_opt_and_gap` demonstrates that heuristic Relax-and-Fix need not
  provide a global lower bound, whereas exact R-RMP solves do).
- **Puerto Rico Case Study & Non-Degenerate Joint Witness (Section 4)**:
  All benchmark parameters, disaster levels 1–3 (`disasterDeviationFraction`), the complete 12-row
  Table 1 experimental dataset (`table1Rows`), parameter monotonicity in `m^d` and `W^d`
  (`IsFeasibleMain.mono_maxDronesPerTruck`, `IsFeasiblePricing.mono_droneRange`), regional budget
  saturation (`uncertaintySet_eq_of_regionBudgets_saturate`), and a complete non-degenerate
  2-satellite, 3-community, 2-region joint witness (`benchmarkInstance`, `benchmarkMainSolution`,
  `isFeasibleMain_and_robust_benchmarkMainSolution`).

Eight statement discrepancies in the compiled source text (free index typos, cyclic return-arc
big-$M$ timing, omitted `y_c` factor in (4b), omitted return arc in `RC_{sℓ}`,
Step 3–4 reduced-cost sign reversal, and Table 1 run-count arithmetic) are documented with
formal Lean counterexamples in `## Formalization Notes`.

## Module Map

| Source Section | `Paper.tex` Lines | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section 2.1 (Def. 1) & Section 3.1 | 329–331, 592–606, 851 | `Papers/arxiv_2207_11879/Network.lean` | `Classical2EVRP`, `IsFeasibleClassical2EVRP`, `singleSatelliteVRP_embedding_feasible_and_cost`, `Instance`, `DroneRoute` |
| Section 3.2 (R-RMP) | 739–793 | `Papers/arxiv_2207_11879/MainProblem.lean` | `MainProblemSolution`, `IsFeasibleMain`, `IsRelaxedMain`, `isFeasibleMain_trivialUnreached`, `routeReducedCost`, `toMixedBinaryProgram` |
| Section 3.3 (Pricing) | 794–842 | `Papers/arxiv_2207_11879/Pricing.lean` | `PricingSolution`, `IsFeasiblePricing`, `pricingReducedCost`, `PricingSolution.toDroneRoute`, `routeReducedCost_toDroneRoute_eq`, `remainingCommunities` |
| Section 3.4 (Scenario Gen.) | 843–884 | `Papers/arxiv_2207_11879/ScenarioGeneration.lean` | `IsBudgetFeasible`, `uncertaintySet`, `inner_strong_duality`, `mccormick_binary_exact`, `IsFeasibleScenarioGen`, `scenarioGen_exact_reformulation` |
| Section 3.5 (C&CG Algorithm) | 886–924 | `Papers/arxiv_2207_11879/Algorithm.lean` | `firstStageObj`, `fullRobustObj`, `rrMP_lowerBound_le_fullRobustObj`, `ccg_eps_optimal_of_termination`, `ccg_new_scenario_not_mem`, `ccg_finite_termination` |
| Section 4 (Results & Witness) | 928–1042 | `Papers/arxiv_2207_11879/Results.lean` | `disasterDeviationFraction`, `table1Rows`, `benchmarkInstance`, `benchmarkMainSolution`, `isFeasibleMain_and_robust_benchmarkMainSolution` |
| Umbrella Export | — | `Papers/arxiv_2207_11879.lean` | Publicly re-exports all six submodules |
