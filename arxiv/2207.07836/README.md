# Envy-Free Trip Planning in Group Trip Planning Query Problem (`arXiv:2207.07836`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Envy\mbox{-}free Trip Planning in Group Trip Planning Query Problem*
- **Author(s)**: Mayank Singhal, Suman Banerjee
- **Copyright**: Copyright © 2022 Mayank Singhal, Suman Banerjee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.07836 (`arXiv:2207.07836v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes all mathematical definitions, algorithms, correctness results, and
complexity bounds in Mayank Singhal and Suman Banerjee, *"Envy-free Trip Planning in Group Trip
Planning Query Problem"* (`arXiv:2207.07836`, `main.tex`) in Lean 4
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Road networks and GTP / Envy-Free GTP problems (Section 2)**: Connected positively weighted
  road networks reuse `SimpleGraph.WeightedGraph` and shortest-path distance
  `SimpleGraph.vertexDist` from `CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.Basic`.
  Individual and aggregated group distances (`Eq:Dist_4`), pairwise envy-freeness
  (`Ref:Def_Envy_Free_GTP`), maximum pairwise distance difference `d^ρ_max`, and the surrogate
  Minimum Additional Distance problem (`Eq:3`) are formalized in full.
- **Product maximization bound (Lemma 1 / `Ref:Lemma_2`)**: Includes both a counterexample showing
  that the literal statement over unrestricted `ℝ^k` fails for every `k ≥ 2`, and the sharp
  repaired statement over `ℝ≥0^k` with unique attainment at `x_i = n / k` (`n > 0`), yielding the
  worst-case POI combination bound `|Q| ≤ (n / k)^k ≤ n^k`.
- **Exhaustive Search Method (Algorithm 1, Theorems 1–2)**: Algorithm 1 (`Algo:1`) is modeled
  directly in `Cslib.Algorithms.Lean.TimeM` over a time-and-peak-space cost monoid, proving
  optimality when a feasible solution exists (Theorem 2, `Th:2`), exact minimum additional distance
  correctness when infeasible (`Eq:3`), and both exact non-asymptotic and asymptotic
  `Cslib.CostIsBigO` complexity bounds `O(n^k · b^2)` in time and `O(n^k + b)` in extra space
  (Theorem 1, `Th:1`).
- **GNN Query-Based Approach (Section 3.2, Theorem 3)**: Modeled both structurally in `Cslib.FreeM`
  (proving the exact distance-table lookup count `b · n_1 + ∑_{j=2}^{k-1} n_j + b · n_k ≤
  b · (n_1 + n_k) + n` and exact GNN/NN minimality equations) and in `TimeM TimeSpaceCost`,
  yielding exact and `Cslib.CostIsBigO` bounds of `O(b · (n_1 + n_k) + n)` time and `O(1)`
  auxiliary working space (Theorem 3, `Th:3`).
- **Analytical observations from Section 4**: Monotonicity of the feasible solution count in `D`
  (`card_feasibleSet_mono`) and the conservation identity `D + ε = d`
  (`threshold_add_minAdditionalDist`) are proved. Empirical dataset benchmarks and plots
  (Section 4, Table 1, Figure 1) are outside the scope of deductive formalization.

## Module Structure

| Module | Contents |
| :--- | :--- |
| [Papers/arxiv_2207_07836.lean](Papers/arxiv_2207_07836/) | Public package entry point re-exporting all submodules |
| [Defs.lean](Papers/arxiv_2207_07836/Defs.lean) | Definitions 1–3 (`RoadNetwork`, `GTPInstance`, `EnvyFreeGTPInstance`), `Eq:Dist_4`, `Eq:3`, `TimeSpaceCost` |
| [ProductBound.lean](Papers/arxiv_2207_07836/ProductBound.lean) | Lemma 1 (`Ref:Lemma_2`) counterexample, sharp AM-GM repair, and `|Q| ≤ (n / k)^k ≤ n^k` |
| [ExhaustiveSearch.lean](Papers/arxiv_2207_07836/ExhaustiveSearch.lean) | Algorithm 1 (`Algo:1`), Theorem 1 (`Th:1`), Theorem 2 (`Th:2`), and surrogate correctness (`Eq:3`) |
| [GNNApprox.lean](Papers/arxiv_2207_07836/GNNApprox.lean) | GNN Query-Based Approach in `Cslib.FreeM` and `TimeM TimeSpaceCost`, and Theorem 3 (`Th:3`) |
| [Witnesses.lean](Papers/arxiv_2207_07836/Witnesses.lean) | Concrete non-degenerate witnesses on a 5-vertex cyclic road network |

## Source Correspondence

| Source Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2207_07836.*`) |
| :--- | :--- |
| Definition 1: Road Network (`main.tex:80-83`) | `RoadNetwork`, `shortestPathDist`, `exists_shortest_path`, `shortestPathDist_pos_of_ne` |
| Definition 2 (`Def:GTP_Query`, `main.tex:87-98`) & Eq. `Eq:Dist_4` (`main.tex:92-94`) | `GTPInstance`, `GTPInstance.poiCombinations`, `GTPInstance.individualDist`, `GTPInstance.aggregatedDist`, `GTPInstance.aggregatedDist_eq_sum_individualDist`, `GTPInstance.IsOptimalGTP` |
| Definition 3 (`Ref:Def_Envy_Free_GTP`, `main.tex:103-118`) & Surrogate (`Eq:3`, `main.tex:239-245`) | `EnvyFreeGTPInstance`, `EnvyFreeGTPInstance.IsEnvyFree`, `EnvyFreeGTPInstance.feasibleSet`, `EnvyFreeGTPInstance.IsOptimalEnvyFree`, `GTPInstance.maxEnvyDiff`, `GTPInstance.minMaxEnvyDiff`, `EnvyFreeGTPInstance.minAdditionalDist`, `EnvyFreeGTPInstance.withThreshold_feasibleSet_nonempty_iff` |
| Lemma 1 (`Ref:Lemma_2`, `main.tex:155-157`) | `lemma_product_unbounded_counterexample`, `lemma_product_not_maximized_on_real`, `lemma_product_le_of_eq_one`, `lemma_product_le_div_pow`, `lemma_product_attained`, `lemma_product_eq_div_pow_iff`, `GTPInstance.card_poiCombinations_le_div_pow`, `GTPInstance.card_poiCombinations_le_pow` |
| Algorithm 1 (`Algo:1`, `main.tex:179-231`) | `RouteRow`, `Algo1Output`, `enumerateCategories`, `unorderedPairs`, `buildRouteRowM`, `buildRouteMatrixM`, `scanFeasibleFlagM`, `findMinAggrFeasibleM`, `findMinMaxDiffM`, `exhaustiveSearch` |
| Theorem 1 (`Th:1`, `main.tex:248-250`) | `exhaustiveSearch_time_le`, `exhaustiveSearch_space_le`, `exhaustiveSearch_time_isBigO`, `exhaustiveSearch_space_isBigO` |
| Theorem 2 (`Th:2`, `main.tex:253-255`) & Surrogate (`main.tex:239-245`) | `exhaustiveSearch_correct`, `exhaustiveSearch_infeasible_minAdditionalDist` |
| Section 3.2 GNN Query-Based Approach (`main.tex:257-277`) & Theorem 3 (`Th:3`, `main.tex:278-280`) | `DistQuery`, `gnnQueryM`, `nnQueryM`, `gnnApproxM`, `gnnApproxM_countQueries_eq`, `gnnApproxM_countQueries_le`, `gnnApproxM_spec`, `gnnApprox`, `ret_gnnApprox_eq_eval`, `gnnApprox_time_le`, `gnnApprox_space_le`, `gnnApprox_time_isBigO`, `gnnApprox_space_isBigO` |
| Section 4 analytical observations (`main.tex:305, 324`) | `EnvyFreeGTPInstance.card_feasibleSet_mono`, `EnvyFreeGTPInstance.threshold_add_minAdditionalDist` |

## Formalization Notes

### Clarified Nonnegativity Hypothesis in Lemma 1 (`Ref:Lemma_2`, `main.tex:155-157`)

In `arXiv:2207.07836` (`main.tex:155-157`), Lemma 1 (`Ref:Lemma_2`) states that
`f(x_1, …, x_k) = ∏_{i ∈ [k]} x_i` on `ℝ^k` attains its maximum subject to `∑_{i ∈ [k]} x_i ≤ n`
at `x_1 = … = x_k = n / k`, without stating the nonnegativity condition `x_i ≥ 0` (which is
implicit in the paper's application where `x_i = n_i = |V_i| ∈ ℕ`).

Over unrestricted `ℝ^k`, for every `k ≥ 2` and every `n : ℝ`, the product `∏ i, x i` is unbounded
above on `{x ∈ ℝ^k | ∑ i, x i ≤ n}`: taking two coordinates equal to `-t` and the remaining
`k - 2` coordinates equal to `1` gives sum `-2t + (k - 2) ≤ n` for sufficiently large `t` and
product `t^2 → ∞`. This is proved under standard Lean axioms in
`Papers.arxiv_2207_07836.lemma_product_unbounded_counterexample` and
`Papers.arxiv_2207_07836.lemma_product_not_maximized_on_real` (while the `k = 1` boundary case
holds over all of `ℝ`, proved in `Papers.arxiv_2207_07836.lemma_product_le_of_eq_one`).

Adding the sharp nonnegativity hypothesis `∀ i, 0 ≤ x i` (with `k > 0`) recovers the exact bound
`∏ i, x i ≤ (n / k)^k` (`Papers.arxiv_2207_07836.lemma_product_le_div_pow`), attained at
`x_i = n / k` (`Papers.arxiv_2207_07836.lemma_product_attained`) and uniquely attained there when
`n > 0` (`Papers.arxiv_2207_07836.lemma_product_eq_div_pow_iff`). All downstream POI combination
and complexity bounds in Theorem 1 follow unconditionally from this repaired lemma.

### Modeling Conventions

- **Cost models and upstream reuse**: Road networks directly reuse `SimpleGraph.WeightedGraph` and
  `SimpleGraph.vertexDist` (`CslibFrontier`). Algorithm 1 and the GNN approach are implemented
  directly in `Cslib.Algorithms.Lean.TimeM` over `TimeSpaceCost`, with asymptotic bounds stated via
  `Cslib.CostIsBigO`; the GNN distance-matrix lookup count is additionally verified structurally
  via `Cslib.FreeM.countQueries`.
- **Standing parameter conventions**: Category subsets `V_1, …, V_k` are pairwise disjoint subsets
  of `V` ("vertices are marked into `k` different categories", `main.tex:88, 104`), so
  `∑ i, |V_i| ≤ n`. The envy threshold distance `D` is nonnegative (`0 ≤ D`). Algorithm 1 operates
  for any fixed constant `k ≥ 1` (`main.tex:158`), while the GNN approach (`2` GNN queries and
  `k - 2` NN queries, `main.tex:258`) operates for `k ≥ 2` nonempty categories, achieving `≤ 5`
  scalar working cells (`O(1)` uniformly in `k`, `b`, and `n`; or `k + 5 = O(1)` for constant `k`
  when storing the output tuple).
