# Approximating Optimization Problems in Graphs with Locational Uncertainty

Lean 4 formalization of Marin Bougeret, Jérémy Omer, and Michael Poss,
*Approximating optimization problems in graphs with locational uncertainty* (`arXiv:2206.08187`).

## Source & Attribution

- **Title**: *Approximating optimization problems in graphs with locational uncertainty*
- **Author(s)**: Marin Bougeret, Jérémy Omer, Michael Poss
- **Copyright**: Copyright © 2022 Marin Bougeret, Jérémy Omer, Michael Poss (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.08187 (`arXiv:2206.08187`); DOI: https://doi.org/10.46298/dmtcs.11175
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Two localized discrepancies in the compiled source (`main.tex`, `arXiv:2206.08187`) were identified and repaired with formal counterexamples under standard Lean axioms:

1. **Proposition 6 (`prop:tight-cliques`, `main.tex:821-828`) — swapped parities in statement**:
   The statement at `main.tex:822` asserts `c^{max}(G) = (2(k-1)/k) c(G)` when `k` is odd and `(2k/(k+1)) c(G)` when `k` is even. The proof at `main.tex:827` computes `c^{max}(K_k) = k(k-1)/2` and `c(K_k) = k^2/4` (even `k`) versus `(k-1)(k+1)/4` (odd `k`), which instead yields ratio `2(k-1)/k` for even `k` and `2k/(k+1)` for odd `k`. Because `2(k-1)/k < 2k/(k+1)` for every `k ≥ 2`, the literal even-`k` equality cannot hold for any positive-cost instance:
   - `Papers.arxiv_2206_08187.clique_costMax_le_even` proves `c^{max}(K_k) ≤ (2(k-1)/k) c(K_k)` for every even `k ≥ 2` in every pseudometric space.
   - `Papers.arxiv_2206_08187.not_tight_cliques_even_literal` disproves the literal even-`k` equality `c^{max}(K_k) = (2k/(k+1)) c(K_k)` whenever `c(K_k) > 0`.
   - `Papers.arxiv_2206_08187.prop_tight_cliques` proves the repaired tight result with the parities established by the paper's proof (`2(k-1)/k` for even `k ≥ 2` and `2k/(k+1)` for odd `k ≥ 3`).

2. **Dynamic programming recursion (`eq:recursion`, `main.tex:1010-1015`) — destination vertex and walk profiles**:
   The recursion in `main.tex:1010-1015` writes `i ≠ s` and `P^{(s, 0)} = (0)` in place of the destination vertex `t` (`i ≠ t`, `P^{(t, 0)} = {(0)}`) and omits `P^{(i, κ-1)}` when indexing paths of at most `κ` edges. More substantially, even after those corrections, iterating `p(i, κ, j, p')` computes profiles of `i → t` walks (with independent adversary realizations per vertex visit) rather than strictly simple paths `G^{i → t}_κ`:
   - `Papers.arxiv_2206_08187.not_simple_path_dp_recursion_literal` exhibits a 4-vertex single-edge graph (`0 ~ 1`, `U_0 = {0}`, `U_1 = {1}`) where the walk `0-1-0-1` yields profile `(3)` in the recursion table at `(s = 0, κ = 3 = n - 1)`, whereas the unique simple-path profile in `P^{(0, 3)}` is `(1)`.
   - Running the recursion over walk profiles (`dpWalkTable`) and applying `SimpleGraph.Walk.bypass` to the selected optimal walk preserves exact optimality for every non-negative symmetric weight function `d` without requiring the triangle inequality (`walkProfile_bypass_le`, `weightRobustCost_bypass_le`), establishing Lemmas 3–4, Theorem 5, Observation 3, and Theorem 6 with their exact stated time and space bounds.

## Modules

| Module | Contents |
| --- | --- |
| `Papers.arxiv_2206_08187.Defs` | Core definitions: `weightCost`, `graphCost`, `dmax`, `costMax`, `robustCost`, `Set`-valued counterparts, `IsPtolemaic`, `IsGeometricMedian`, `SubgraphOptProblem`, approximation predicates |
| `Papers.arxiv_2206_08187.GeneralApprox` | Metric structure of `d^{max}`, Observation 1, Theorems 1–4, Lemmas 1–2, Example 1 |
| `Papers.arxiv_2206_08187.SpecificGraphs` | Propositions 1–4, Observation 2, Corollaries 1–3, Remark 1 |
| `Papers.arxiv_2206_08187.CliquesStarsTrees` | Propositions 5–9, Corollary 4, `not_tight_cliques_even_literal` |
| `Papers.arxiv_2206_08187.EuclideanTrees` | Proposition 10 (all dimensions `0, 1, ≥ 2`, plus `EuclideanSpace ℝ (Fin ℓ)`) |
| `Papers.arxiv_2206_08187.ShortestPathProfiles` | Walk profiles, `walkProfile_bypass_le`, `not_simple_path_dp_recursion_literal`, `n_P ≤ n_val^σ`, small-metric and integer-weight bounds |
| `Papers.arxiv_2206_08187.ShortestPathDP` | `Cslib.Algorithms.Lean.TimeM ℕ` DP algorithms, bit-space bounds, Lemmas 3–4, Theorem 5, Observation 3, small-metric and integer-weight corollaries |
| `Papers.arxiv_2206_08187.ShortestPathTwoApprox` | Path degree bound, Bellman-Ford `2`-approximation `twoApproxPathM`, Section 3.2 rounding observations |
| `Papers.arxiv_2206_08187.ShortestPathFPTAS` | Good-profile integer DP `goodDpSolveM`, Theorem 6 (`theorem_fptas`, `theorem_fptas_finset`), non-vacuity witness `witness_fptas_triangle_graph` |

## Upstream Libraries Reused

- `Mathlib.Geometry.Euclidean.Sphere.Ptolemy` (`EuclideanGeometry.mul_dist_le_mul_dist_add_mul_dist`) for proving every real inner product space is Ptolemaic (`isPtolemaic_of_innerProductSpace`).
- `TauCeti.Combinatorics.SimpleGraph.Coloring.Edge` (`SimpleGraph.EdgeColorable`, `SimpleGraph.chromaticIndex`), `TauCeti.Combinatorics.SimpleGraph.PathGraph`, and `TauCeti.Combinatorics.SimpleGraph.CycleGraph` for edge-coloring, path, and cycle bounds in `SpecificGraphs.lean`.
- `PaperLib.Combinatorics.SimpleGraph.RootedTree` (`IsTree.IsChild`, `treeParent`, `childrenFinset`, `vertexLength`) for rooted-tree decompositions in `CliquesStarsTrees.lean` and `EuclideanTrees.lean`.
- `Cslib.Algorithms.Lean.TimeM` (`TimeM`) for explicit RAM tick accounting in `ShortestPathDP.lean`, `ShortestPathTwoApprox.lean`, and `ShortestPathFPTAS.lean`.

## Formalized Results

All declarations live inside `namespace Papers.arxiv_2206_08187`.

| Paper item (`main.tex`) | Lean declaration(s) | Module |
| --- | --- | --- |
| Metric property of `d^{max}` (`main.tex:418-420`) | `dmaxDist`, `dmaxPseudoMetricSpace`, `dmax_eq_zero_iff`, `costMax_eq_weightCost_dmaxDist` | `GeneralApprox` |
| Observation 1 (`main.tex:404-409`) | `observation_geometric_median_unbounded` | `GeneralApprox` |
| Algorithm 1 & Theorem 1 (`thm:approx`, `main.tex:369-391, 422-436`) | `theorem_approx_transfer` | `GeneralApprox` |
| Algorithm 2 & Theorem 2 (`thm:approx:gnl`, `main.tex:466-494`) | `theorem_approx_general_ptolemaic`, `theorem_approx_general` | `GeneralApprox` |
| Lemma 1 (`lem:triangle`, `main.tex:517-530`) | `lemma_ptolemaic_triangle` | `GeneralApprox` |
| Theorem 3 (`thm:constant_ratio_general`, `main.tex:535-565`) | `theorem_constant_ratio_ptolemaic` | `GeneralApprox` |
| Example 1 (`example:nonptolemaic`, `main.tex:581-596`) | `NonPtolemaicPoint`, `example_nonptolemaic` | `GeneralApprox` |
| Lemma 2 (`lem:triangle_any_distance`, `main.tex:599-611`) | `lemma_triangle_any_distance` | `GeneralApprox` |
| Theorem 4 (`thm:constant_ratio_non_pto`, `main.tex:616-633`) | `theorem_constant_ratio_general_metric` | `GeneralApprox` |
| Proposition 1 (`prop:graph-union`, `main.tex:646-669`) | `prop_graph_union`, `prop_graph_union_disjoint` | `SpecificGraphs` |
| Observation 2 (`obs:edge`, `main.tex:672-675`) | `obs_single_edge` | `SpecificGraphs` |
| Corollary 1 (`main.tex:677-679`) | `cor_matching` | `SpecificGraphs` |
| Corollary 2 (`cor:block-coloring`, `main.tex:682-687`) | `cor_edge_colorable`, `cor_block_coloring` | `SpecificGraphs` |
| Proposition 2 (`prop:delta`, `main.tex:694-727`) | `prop_max_degree` | `SpecificGraphs` |
| Corollary 3 (`cor:ratio_paths_cycles`, `main.tex:731-733`) | `cor_ratio_paths_cycles`, `cor_ratio_pathGraph`, `cor_ratio_cycleGraph` | `SpecificGraphs` |
| Proposition 3 (`prop:tight-paths`, `main.tex:736-744`) | `prop_tight_paths` | `SpecificGraphs` |
| Proposition 4 (`prop:tight-cycles`, `main.tex:745-753`) | `prop_tight_cycles` | `SpecificGraphs` |
| Remark 1 (`main.tex:757-769`) | `remark_three_cycle_bound`, `remark_three_cycle_tight` | `SpecificGraphs` |
| Proposition 5 (`prop:cliques`, `main.tex:776-817`) | `prop_cliques` | `CliquesStarsTrees` |
| Proposition 6 (`prop:tight-cliques`, `main.tex:821-828`) | `clique_costMax_le_even`, `not_tight_cliques_even_literal`, `prop_tight_cliques` | `CliquesStarsTrees` |
| Proposition 7 (`prop:stars`, `main.tex:834-842`) | `prop_stars_ptolemaic` | `CliquesStarsTrees` |
| Corollary 4 (`cor:star`, `main.tex:844-849`) | `cor_stars` | `CliquesStarsTrees` |
| Proposition 8 (`prop:tight-stars`, `main.tex:853-870`) | `TightStarPoint`, `prop_tight_stars` | `CliquesStarsTrees` |
| Proposition 9 (`prop:tree`, `main.tex:879-887`) | `prop_tree` | `CliquesStarsTrees` |
| Proposition 10 & Remark 2 (`prop:tree_eucl`, `main.tex:891-952`) | `prop_tree_euclidean_balls`, `prop_tree_euclidean_space_balls` | `EuclideanTrees` |
| DP recursion (`eq:recursion`, `main.tex:1010-1015`) | `not_simple_path_dp_recursion_literal`, `mem_dpWalkTable_iff`, `walkProfile_bypass_le` | `ShortestPathProfiles` |
| Lemma 3 (`lemma:laststep`, `main.tex:999-1007`) | `selectOptimalM`, `lemma_laststep` | `ShortestPathDP` |
| Lemma 4 (`lemma:recursioncomplexity`, `main.tex:1017-1031`) | `dpStepM`, `lemma_recursioncomplexity` | `ShortestPathDP` |
| Theorem 5 (`thm:dp`, `main.tex:1034-1040`) | `dpSolveM`, `theorem_dp`, `theorem_dp_finset` | `ShortestPathDP` |
| Observation 3 (`obs:dp`, `main.tex:1043-1046`) | `dpProfileCount_le_dpValCount_pow`, `obs_dp` | `ShortestPathProfiles`, `ShortestPathDP` |
| Small-metric & integer-weight corollaries (`main.tex:1047`) | `dpValCount_le_small_metric`, `theorem_dp_small_metric`, `dpValCount_le_integer_weights`, `theorem_dp_integer_weights` | `ShortestPathProfiles`, `ShortestPathDP` |
| `2`-approximation & rounding observations (`main.tex:1052, 1062-1074`) | `twoApproxPathM`, `twoApproxPathM_spec`, `nearestRoundedDist_not_triangle`, `dist_le_roundedDist`, `roundedDist_le_dist_add`, `robustCost_le_rounded`, `rounded_le_robustCost_add` | `ShortestPathTwoApprox` |
| Theorem 6 (`thm:fptas`, `main.tex:1053-1096`) | `goodDpSolveM`, `fptasSolveM`, `theorem_fptas`, `theorem_fptas_finset`, `witness_fptas_triangle_graph` | `ShortestPathFPTAS` |
