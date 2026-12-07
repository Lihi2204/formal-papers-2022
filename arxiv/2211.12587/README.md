# Formalization of *Joint Facility and Demand Location Problem* (`arXiv:2211.12587`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a `sorry`-free Lean 4 formalization of the mathematical formulations, network flow reductions, exactness theorems, search algorithms, and case-study evaluation bounds from Ali Kaan Kurbanzade and Julia Gaudio, *Joint Facility and Demand Location Problem* (`arXiv:2211.12587`, 2022-11-22).

## Formalization Notes

All mathematical formulations, network flow reductions, feasibility thresholds, and global existence properties in `main.tex` (`arXiv:2211.12587`, 2022-11-22) hold as stated. In Section 3, the literal pseudocode listings of Algorithms 3 and 4 contain index/loop-maintenance slips relative to their accompanying prose descriptions; the formalization documents concrete counterexamples to the literal pseudocode and proves soundness and optimality for the repaired algorithms.

### 1. Algorithm 3 Binary Search Loop (`main.tex`, lines 302–328)

- **Compiled source statement**: In , line 302 initializes `mid ← ⌊(low + high) / 2⌋` *before* `while low < high - 1` (line 303), updates `high ← mid` or `low ← mid + 1` inside the loop without recomputing `mid`, and returns `S[mid]` at line 328.
- **Note**:
  1. Because `mid` is not updated inside the `while` loop, a single infeasible step with `(low, high) = (0, 3)` sets `low ← 2` and exits `low < high - 1` (`¬ 2 < 2`), returning the infeasible value `S[1]`; conversely, a feasible step from `(0, 4)` sets `high ← 2` while keeping `mid = 2` and `0 < 2 - 1`, creating a non-terminating fixed point.
  2. Even when `mid` is recomputed at the top of each iteration, the guard `while low < high - 1` together with returning `S[mid]` exits when `(low, high) = (0, 1)` without testing `S[0]`, returning a strictly suboptimal threshold when `S[0]` is feasible.
- **Counterexamples & repair (`Papers/arxiv_2211_12587/CenterBinarySearch.lean`)**:
  - Concrete counterexamples are proved in `alg3Literal_frozen_mid_infeasible_witness`, `alg3Literal_frozen_mid_nonterminating_witness`, and `alg3Literal_while_lt_sub_one_suboptimal_witness`.
  - The repaired binary search `centerBinarySearch` recomputes `mid := (low + high) / 2` inside `while low < high` and returns `S[low]`, proved exact in `alg3_repaired_eq_fixedFacCenterOpt`, `alg3_repaired_full_eq_fixedFacCenterOpt`, and `alg3_nonColocated_repaired_eq_fixedFacCenterOptNonColoc` within `Nat.clog 2 (high - low + 1)` steps (`centerBinarySearch_steps_le`).

### 2. Algorithm 4 Zone Improvement Heuristic (`main.tex`, lines 353–360)

- **Compiled source statement**: In , for each `j ∈ F`, line 357 checks `J(R_j) \ F_bar = ∅`, line 358 selects `j' ∈ J(R_j) \ F_bar` minimizing `max_{i ∈ Z_j} c_{ij'}`, and line 359 tests `max_{i ∈ Z_{j'}} c_{ij'} < max_{i ∈ Z_{j'}} c_{ij}` before inserting `j'` or `j` into `F_bar`.
- **Note**:
  1. Line 359 evaluates the maximum over `Z_{j'}` (which is empty for every closed candidate facility `j' ∉ F`, and refers to another facility's demand zone when `j' ∈ F`) rather than over `Z_j` as described in the prose on line 336 ("reassign all demand points in `Z_j` to a facility in `R_j`").
  2. Excluding only `F_bar` rather than `F_bar ∪ (rem \ {j})` allows an early iteration to pick an unprocessed open facility `j' ∈ F`, which can later be inserted a second time when its own zone is processed, reducing `|F_bar|` below `k`.
  3. In the non-colocated setting (`I = J`, Constraint , line 379), candidate replacement facilities `j'` must also be disjoint from `D` so that `D ∩ F_bar = ∅` is preserved.
- **Counterexamples & repair (`Papers/arxiv_2211_12587/ZoneImprovement.lean`)**:
  - Concrete counterexamples are proved in `alg4Literal_wrong_zone_subscript_witness`, `alg4Literal_card_drop_witness`, and `alg4Literal_colocation_witness`.
  - The repaired sequential zone improvement operators `zoneImprovement` and `zoneImprovementNonColoc` compare `max_{i ∈ Z_j} c_{ij'} < max_{i ∈ Z_j} c_{ij}`, exclude `F_bar ∪ (rem \ {j})` (and `D` in the non-colocated variant), and are proved to preserve combinatorial feasibility, facility count `k`, non-colocation, and regional demand bounds while monotonically non-increasing `activeMaxCost` (`zoneImprovement_sound`, `zoneImprovement_nonColocated_sound`).

## Source & Attribution

- **Title**: *Joint Facility and Demand Location Problem*
- **Author(s)**: Ali Kaan Kurbanzade, Julia Gaudio
- **Copyright**: Copyright © 2022 Ali Kaan Kurbanzade, Julia Gaudio (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.12587 (`arXiv:2211.12587v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical scope**:
  - **Section 2 (`Formulation.lean`, `FormulationExistence.lean`)**: Integer programming, linear relaxation, non-colocation (`z_j + y_j ≤ 1`), center epigraph (`c_{ij} x_{ij} ≤ δ`), and combinatorial `(F, D, assign)` formulations for JFDLP-$k$-median and JFDLP-$k$-center, exact feasibility thresholds (`d ≤ |I|`, `k ≤ |J|`, `d ≤ C * k`, and `d + k ≤ |J|` under non-colocation), global existence of optimal solutions, and parameter feasibility for the Table 2 case-study instances.
  - **Section 2.1 & Figure 1 (`RegionalConstraints.lean`, `RegionalGrid.lean`)**: Two-sided and lower-bound regional demand constraints, capacitated network flow encoding with source `A` and dummy node `G`, source-edge saturation, integer rounding equivalence (`exists_binary_regional_demand_iff_exists_real`), the concrete `d = 25` five-region Figure 1 instance (plus an infeasibility witness at `d = 14`), and Section 4 `2^{2g}` dyadic grid partitions with 70% population-proportional lower bounds.
  - **Section 1, Figure 2, & Section 3 Algorithms 2–3 subproblems (`FixedFacilityFlow.lean`, `FixedFacilityOptima.lean`)**: Minimum-cost prescribed-excess network flow reduction for fixed open facilities `F`, proving integrality and LP-exactness of Algorithm 2 (`alg2_lp_exact_eq_ip`, `alg2_nonColocated_lp_exact_eq_ip`) and Algorithm 3's distance-cutoff subproblems (`alg3_threshold_lp_feasible_iff_ip`, `alg3_nonColocated_threshold_lp_feasible_iff_ip`), alongside Figure 2(a) fixed-demand/fixed-facility integrality and strict integrality-gap counterexamples for Figure 2(b) and the full JFDLP relaxation (Figure 2(d)).
  - **Section 3 Algorithms 1, 3, & 4 (`LocalSearch.lean`, `CenterBinarySearch.lean`, `ZoneImprovement.lean`)**: First-improvement 1-swap local search (`Algorithm 1`) with ranking permutation invariance, Johnson-graph swap connectivity, finite-state convergence within $\binom{|J|}{k}$ outer iterations, and end-to-end soundness; guarded `WithTop ℝ` fixed-facility $k$-center optima and repaired binary search (`Algorithm 3`) terminating in $\lceil \log_2(\text{high} - \text{low} + 1) \rceil$ steps; and zone decomposition, bounding rectangles, and repaired sequential zone improvement (`Algorithm 4`), together with concrete witnesses documenting pseudocode discrepancies in literal Algorithms 3 and 4 (see `## Formalization Notes`).
  - **Sections 4–5 (`CaseStudy.lean`)**: Florida ZIP code population threshold filtering (`1044 - 111 = 933` at threshold `250`), dyadic grid refinement (`g + 1` to `g`), redundancy of the `g = 0` regional lower bound, search-space monotonicity under tightened regional bounds, combined non-colocated regional JFDLP feasibility on the Table 2 City and ZIP instances, and exact algebraic properties and optimality sandwich bounds for the Section 5 percentage-difference and MIP optimality-gap metrics.
- **Out of formal scope**: Empirical Gurobi 9.0.3 runtime measurements, GIS map data, and numerical benchmark tables (`Tables 3–7`, `Figures 4–6`) are computational experiments rather than mathematical theorems and are not formalized.

## Module Structure

All declarations live in `namespace Papers.arxiv_2211_12587`, imported centrally through `Papers/arxiv_2211_12587.lean`:

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2211_12587.lean` | All | Public module entrypoint importing all submodules |
| `Papers/arxiv_2211_12587/Formulation.lean` | §2 (–, ) | Median/center objectives, IP/LP/center/non-colocation feasibility, combinatorial encoding |
| `Papers/arxiv_2211_12587/FormulationExistence.lean` | §2, §4 | Converse combinatorial extraction, exact feasibility thresholds, global optimal existence, Table 2 feasibility |
| `Papers/arxiv_2211_12587/RegionalConstraints.lean` | §2.1 | Regional demand bounds, capacitated flow network, source saturation, flow-demand equivalence, infeasibility criteria |
| `Papers/arxiv_2211_12587/RegionalGrid.lean` | §2.1, §4 | Integer rounding for regional demand, Figure 1 witness (`d = 25`), `2^{2g}` dyadic grids, 70% proportional lower bounds |
| `Papers/arxiv_2211_12587/FixedFacilityFlow.lean` | §1, §3 | Fixed-facility LP/IP/cutoff predicates and prescribed-excess network flow construction |
| `Papers/arxiv_2211_12587/FixedFacilityOptima.lean` | §1, §3 | Network flow LP-exactness for Algorithms 2 & 3, guarded `WithTop ℝ` optima, Figure 2 integrality-gap witnesses |
| `Papers/arxiv_2211_12587/LocalSearch.lean` | §3 | 1-facility swaps, Johnson-graph connectivity, `RankFacilities` specification, Algorithm 1 convergence & soundness |
| `Papers/arxiv_2211_12587/CenterBinarySearch.lean` | §3 | Guarded $k$-center optima, repaired Algorithm 3 binary search correctness & step bound, literal pseudocode witnesses |
| `Papers/arxiv_2211_12587/ZoneImprovement.lean` | §3 | Zone decomposition, bounding rectangles, repaired Algorithm 4 soundness, literal pseudocode witnesses |
| `Papers/arxiv_2211_12587/CaseStudy.lean` | §4, §5 | Population filtering, dyadic grid refinement & search-space monotonicity, regional Table 2 feasibility, `percentDiff` & `mipGap` bounds |
