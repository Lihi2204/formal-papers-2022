# Approximate the Individually Fair k-Center with Outliers (`arXiv:2201.04849`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the theoretical results in Sections 2–3 of *Approximate the individually fair k-center with outliers* (`arXiv:2201.04849v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Approximate the individually fair k-center with outliers*
- **Author(s)**: Lu Han, Dachuan Xu, Yicheng Xu, Ping Yang
- **Copyright**: Copyright © 2022 Lu Han, Dachuan Xu, Yicheng Xu, Ping Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.04849 (`arXiv:2201.04849v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

For a finite metric space `V` of cardinality `n`, center budget `k`, and outlier budget `q`, the outlier-related neighborhood radius `NR_q(i)` of `i ∈ V` is the distance from `i` to its `⌈(n - q) / k⌉`-th nearest neighbor (counting `i` itself as its 1st nearest neighbor). A feasible solution `(S, O, σ)` selects at most `k` centers `S ⊆ V` and at most `q` outliers `O ⊆ V`, assigning each served vertex `i ∈ V \ O` to `σ(i) ∈ S` to minimize the outlier-related fairness ratio

$$\alpha(S, O, \sigma) = \max_{i \in V \setminus O} \frac{d(\sigma(i), i)}{NR_q(i)}.$$

All theoretical definitions, algorithms (Algorithms 1–4), observations (Observations 1–3 and 5–7), lemmas (Lemmas 4, 8–10, and 12–13), theorems (Theorems 11 and 14), and Example 1 in Sections 2–3 of `arXiv:2201.04849v1` are formalized under standard Lean axioms. All four algorithms are specified both relationally (covering every valid execution under arbitrary `arg min` tie-breaking) and as concrete terminating Lean functions (`alg1`, `alg2`, `alg3`, `alg4`) proved to inhabit their specifications.

To avoid division by zero in `d(σ(i), i) / NR_q(i)`, the ratio lower bound (Lemma 10) and 4-approximation guarantees (Theorems 11 and 14) are proved in full generality on any finite `PseudoMetricSpace V` with `0 < k`, `q < |V|`, and `∀ i, 0 < NR_q(i)`, and specialized directly to any finite `MetricSpace V` with `0 < k` and `k + q < |V|` (where `⌈(|V| - q) / k⌉ ≥ 2` guarantees `0 < NR_q(i)` automatically). All division-free structural observations, feasibility lemmas, and multiplicative distance bounds hold on arbitrary finite `PseudoMetricSpace V` with `0 < k`.

The empirical experiments on synthetic instances and the Shenzhen POI dataset in Section 4 (`main.tex:701-827`) are outside the scope of deductive formalization.

## Modules

- `Papers/arxiv_2201_04849/Defs.lean`: Core IFkCO and IFkC definitions (`outlierRank`, `neighborBall`, `outlierNeighborhoodRadius`, `neighborhoodRadius`, `Solution`, `IFkCSolution`, `IsNearestAssign`, `fairnessRatio`, `ifkcFairnessRatio`, `optFairnessRatio`, `IsOptimal`), threshold characterizations via `Fintype.orderStatistic`, bridge to `Cslib.Algorithms.Lean.KCenter.centerDist`, and attainment of `OPT`.
- `Papers/arxiv_2201_04849/Greedy.lean`: Shared greedy center-selection loop (`IsGreedyTrace`, `greedyLoop`), distinctness and covering guarantees, disjoint neighborhood-ball packing, and cardinality bounds.
- `Papers/arxiv_2201_04849/NaiveAlgorithm.lean`: Algorithm 1 (`IsAlg1Run`, `alg1`), Observations 1–3, Lemma 4, IFkC ratio bound, and Example 1 (`Example1Point`, `example1_alg1_ratio_gap`).
- `Papers/arxiv_2201_04849/BasicAlgorithm.lean`: Parameterized basic loop (`IsParamBasicRun`, `paramBasicAlg`), Algorithm 2 (`IsAlg2Run`, `alg2`), Observations 5–7, Lemmas 8–10, Theorem 11 (4-approximation for Algorithm 2), and Algorithm 2 analysis on Example 1 (`example1_alg2_optimal_no_outliers`).
- `Papers/arxiv_2201_04849/RefinedAlgorithm.lean`: Algorithm 3 (`IsAlg3Steps`, `IsAlg3Run`, `alg3`), Lemmas 12–13, Theorem 14 (4-approximation for Algorithm 3), Algorithm 4 (`IsAlg4Steps`, `IsAlg4Run`, `alg4`, feasibility and IFkC bound), and the 5-point joint non-vacuity witness (`joint_nonvacuity_theorems_one_and_two`).
- `Papers/arxiv_2201_04849.lean`: Public umbrella re-exporting all five submodules.

## Main Results

All declarations live in `namespace Papers.arxiv_2201_04849`. Item numbers follow the compiled shared theorem counter of `main.tex` (where observations, lemmas, and theorems share a single counter); Lean declaration prefixes (`obs4`–`obs6`, `lem1`–`lem6`, `thm1`–`thm2`) reflect per-environment order.

| Paper Item (`main.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Section 2.1 definitions (`main.tex:206-237`) | `outlierNeighborhoodRadius`, `neighborhoodRadius`, `Solution`, `IFkCSolution`, `fairnessRatio`, `ifkcFairnessRatio`, `optFairnessRatio`, `exists_isOptimal` |
| Algorithm 1 (`main.tex:243-267`) | `IsAlg1Run`, `alg1`, `isAlg1Run_alg1` |
| Observation 1 (`main.tex:272-274`) | `obs1_alg1_neighborBall_card` |
| Observation 2 (`main.tex:276-283`) | `obs2_alg1_other_neighbor_not_center` |
| Observation 3 (`main.tex:284-290`) | `obs3_alg1_neighborBall_disjoint` |
| Lemma 4 (`main.tex:312-324`) | `lem1_alg1_feasible` |
| Example 1 (`main.tex:328-352`) | `Example1Point`, `example1_isAlg1Run_bad`, `example1_alg1_fairnessRatio`, `example1_isOptimal`, `example1_optFairnessRatio_eq_one`, `example1_alg1_ratio_gap` |
| Algorithm 2 (`main.tex:372-398`) | `IsAlg2Run`, `alg2`, `isAlg2Run_alg2` |
| Observation 5 (`main.tex:403-405`) | `obs4_alg2_neighborBall_card` |
| Observation 6 (`main.tex:407-414`) | `obs5_alg2_other_neighbor_not_center` |
| Observation 7 (`main.tex:415-421`) | `obs6_alg2_neighborBall_disjoint` |
| Lemma 8 (`main.tex:426-437`) | `lem2_alg2_feasible` |
| Lemma 9 (`main.tex:442-459`) | `lem3_alg2_dist_le_two_mul`, `lem3_alg2_fairnessRatio_le_two` |
| Lemma 10 (`main.tex:462-485`) | `lem4_exists_radius_le_two_mul_dist`, `lem4_opt_fairnessRatio_ge_half_of_radius_pos`, `lem4_opt_fairnessRatio_ge_half` |
| Theorem 11 (`main.tex:489-491`) | `thm1_alg2_four_approx_of_radius_pos`, `thm1_alg2_four_approx`, `thm1_alg2_four_approx_concrete` |
| Example 1 Algorithm 2 remark (`main.tex:493`) | `example1_alg2_optimal_no_outliers` |
| Algorithm 3 (`main.tex:503-551`) | `IsAlg3Steps`, `IsAlg3Run`, `alg3`, `isAlg3Run_alg3`, `IsAlg3Steps.invariant` |
| Lemma 12 (`main.tex:609-615`) | `lem5_alg3_feasible` |
| Lemma 13 (`main.tex:619-641`) | `lem6_alg3_dist_le_two_mul`, `lem6_alg3_fairnessRatio_le_two` |
| Theorem 14 (`main.tex:644-646`) | `thm2_alg3_four_approx_of_radius_pos`, `thm2_alg3_four_approx`, `thm2_alg3_four_approx_concrete` |
| Algorithm 4 (`main.tex:650-698`) | `IsAlg4Steps`, `IsAlg4Run`, `alg4`, `isAlg4Run_alg4`, `alg4_feasible`, `alg4_ifkc_fairnessRatio_le_two` |

## Upstream Libraries Reused

- `Mathlib.Topology.MetricSpace.Defs`: `PseudoMetricSpace`, `MetricSpace`, and `dist`.
- `CslibFrontier.Foundations.Data.Fintype.OrderStatistic`: `Fintype.orderStatistic`, `Fintype.orderStatistic_isOrderStatistic`, and `Fintype.lt_orderStatistic_iff` for defining and characterizing `NR_q(i)` and `NR(i)`.
- `CslibFrontier.Algorithms.Lean.KCenter.Basic`: `Cslib.Algorithms.Lean.KCenter.centerDist`, connected to nearest-center assignments in `coe_dist_eq_centerDist_of_isNearestAssign`.

## Formalization Notes

- **Outlier set of Algorithm 2 on Example 1 (`main.tex:493`, `arXiv:2201.04849v1`)**: Following Theorem 11, the informal remark at `main.tex:493` states that when Algorithm 2 runs on Example 1 (`V = {h, i, j}`, `d(h, i) = d(h, j) = M > 1`, `d(i, j) = 1`, `k = 1`, `q = 1`), it selects `i` or `j` as the center and leaves `h` as an outlier, thereby outputting an optimal solution. Under Algorithm 2's Step 1 update rule `P := {v ∈ P | d_{vs} > 2 NR_q(v)}` (`main.tex:390`), once `s ∈ {i, j}` is chosen, vertex `h` satisfies `d_{hs} = M ≤ 2M = 2 NR_1(h)` and is removed from `P`. Consequently, every execution of Algorithm 2 outputs `O = ∅` rather than `O = {h}`. The optimality conclusion still holds (`α({s}, ∅, σ) = 1 = OPT`, since `d_{hs} / NR_1(h) = M / M = 1`). This exact behavior—including `sol.outliers = ∅`, `sol.outliers ≠ {exH M hM}`, and `IsOptimal 1 1 sol` for every `M > 1`—is proved in `Papers.arxiv_2201_04849.example1_alg2_optimal_no_outliers`.
- **Minor notation slip in Observation 6's proof (`main.tex:411`, `arXiv:2201.04849v1`)**: The proof line writes `2 NR(i)` in place of `2 NR_q(i)`; the statement of Observation 6 holds as written and is proved in `Papers.arxiv_2201_04849.obs5_alg2_other_neighbor_not_center`.
