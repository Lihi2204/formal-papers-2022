# Small Proofs from Congruence Closure

Lean 4 formalization of *Small Proofs from Congruence Closure* by Oliver Flatt, Samuel Coward, Max Willsey, Zachary Tatlock, and Pavel Panchekha (`arXiv:2209.03398`), all declarations residing in `namespace Papers.arxiv_2209_03398` and exported via `Papers.arxiv_2209_03398`.

## Source & Attribution

- **Title**: *Small Proofs from Congruence Closure*
- **Author(s)**: Oliver Flatt, Samuel Coward, Max Willsey, Zachary Tatlock, Pavel Panchekha
- **Copyright**: Copyright © 2022 Oliver Flatt, Samuel Coward, Max Willsey, Zachary Tatlock, Pavel Panchekha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.03398 (`arXiv:2209.03398`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes all mathematical definitions (Definitions 1–8), algorithms (Figures 3–6), correctness proofs, complexity bounds, and running examples in Sections 2–5 of `arXiv:2209.03398`:

- **C-graphs, e-connectivity, DAG size, and proof trees** (Sections 2–3.1, 4): undirected c-graphs `(G, j)`, mutually recursive edge validity and e-connectivity, DAG size `|E \ C|`, valid sub-c-graphs, the Minimum DAG Size Problem, explicit congruence proof trees with acyclic pruning, first-order term soundness, and universal exponential tree-size and strict-size bounds.
- **Exact Minimum DAG Size via ILP** (Section 3.2, Figure 3): counterexamples showing why the literal Figure 3 constraints and `ℓ = |C|^{|C|+1} |E|` bound require slight repairs, followed by the repaired ILP formulation and an exact soundness, completeness, and optimality equivalence with Definition 6.
- **Optimal Proof Tree Size (`TreeOpt`)** (Section 4, Figure 4): the Minimum Tree Size Problem (Definition 8), monotone convergence of iterative edge reweighting to the exact minimum tree size within `|C|` iterations, a verified bridge to Dijkstra's shortest-path algorithm, and `O(n^3)` / `O(n^5)` complexity bounds.
- **Greedy Proof Optimization and Reduced-Forest Size Estimation** (Section 5, Figures 5–6): the worklist greedy algorithm `greedy` with structural termination, step bounds (`≤ T + 1`), soundness, optimality when given exact tree-size estimates, a concrete witness of strict non-optimality when using reduced-forest estimates, acyclic rooted spanning forests with the LCA tree-size formula `size[a] + size[b] - 2 * size[lca(a, b)]`, counterexamples and full repair of the Figure 6 weighted union-find estimator, and complexity bridges (`O(n log n)` and `O(m α(n))`).
- **Empirical Sections**: Sections 6 (*Evaluation*, empirical benchmarks on Z3, Herbie, `egg`, and Intel RTL) and 7 (*Conclusion and Future Work*) report empirical measurements and engineering discussion rather than mathematical theorems and are therefore outside the scope of theorem proving.

## Module Structure

- [`Papers/arxiv_2209_03398.lean`](Papers/arxiv_2209_03398/): Root umbrella exporting all eight submodules.
- [`Papers/arxiv_2209_03398/CGraph.lean`](Papers/arxiv_2209_03398/CGraph.lean): Definitions 1–7, `CGraph`, `EConnected`, `ValidEdge`, `IsSubCGraph`, `IsMinDagSize`, `ProofTree`, acyclic pruning (`ProofTree.exists_isAcyclic_le`), stratified connectivity, `minDagSize_le_minTreeSize`, and `exists_minDagSize`.
- [`Papers/arxiv_2209_03398/ProofBounds.lean`](Papers/arxiv_2209_03398/ProofBounds.lean): Universal exponential proof-tree bounds (`CGraph.exists_proofTree_bounds`, `minStrictSize_lt_exp_bound`, `minTreeSize_le_exp_bound`) and first-order term congruence-closure soundness (`TermCongruenceClosure`, `CGraph.TermSound`).
- [`Papers/arxiv_2209_03398/ILP.lean`](Papers/arxiv_2209_03398/ILP.lean): Literal Figure 3 ILP and `ℓ` counterexamples (`literalILP_isEmpty`, `literalBigM_lt_minTreeSize_zero_cong`, `literalBigM_lt_minTreeSize_one_cong`), `RepairedILPSolution`, and exact optimality equivalence (`repairedILP_minObjective_eq`).
- [`Papers/arxiv_2209_03398/TreeOpt.lean`](Papers/arxiv_2209_03398/TreeOpt.lean): `CWalk`, `weightedDist`, Definition 8 (`IsMinTreeSize`), Figure 4 `treeOptWeights` / `optimalTreeSize`, exact optimality (`optimalTreeSize_eq_minTreeSize`, `exists_minTreeSize_solution`), verified Dijkstra bridge (`dijkstra_computes_weightedDist`), and complexity bounds (`treeOpt_sparse_bound_n3`, `treeOpt_apsp_bound_n5`, `treeOpt_dense_product_exceeds_n5`).
- [`Papers/arxiv_2209_03398/Greedy.lean`](Papers/arxiv_2209_03398/Greedy.lean): Figure 5 `GreedyState`, `greedyProcessWalk`, `greedyLoop`, `greedy`, termination and step bounds (`greedy_todo_empty`, `greedy_steps_le`), soundness (`greedy_sound`), optimality under exact estimates (`greedy_optimal_of_exact_estimates`, `greedy_optimal_of_pos_fuel`, `exists_exact_oracle_greedy_optimal`), and work bounds (`greedy_unbounded_work_bound`, `greedy_bounded_work_bound`).
- [`Papers/arxiv_2209_03398/ReducedForest.lean`](Papers/arxiv_2209_03398/ReducedForest.lean): `RootedForest`, cut lemma, `SimpleGraph.IsAcyclic` bridge (`RootedForest.isAcyclic`), `lca`, `pathEdges`, `treeSize_eq_rootSize_sub`, `treeSize_eq_minTreeSize`, well-founded justification rank (`pairRank_lt_of_mem_pathEdges`), and spanning-forest reduction (`spanningForest_reduces_cgraph`).
- [`Papers/arxiv_2209_03398/ForestEstimate.lean`](Papers/arxiv_2209_03398/ForestEstimate.lean): Literal Figure 6 pseudocode counterexamples (`literalPathCompress_wrong`, `literalWhileLoop_stuck`, `literalLinkBeforeTraverse_corrupts_size`), repaired weighted union-find estimator (`UFState`, `ufFind`, `ufLink`, `traverse`, `estimateAll`), exactness and operation bounds (`estimateAll_correct`), union-find complexity bridges (`unionFind_nlogn_bound`, `unionFind_tarjan_alpha_bound`), and end-to-end integration (`greedy_with_forestEstimates_sound`).
- [`Papers/arxiv_2209_03398/Examples.lean`](Papers/arxiv_2209_03398/Examples.lean): Concrete running examples and non-degenerate inhabitation witnesses (`runningExample_termSound`, `runningExample_dag_lt_tree`, `triangle_cgraph_vs_spanningTree`, `fig2_example`, `greedy_not_optimal`, `fig5_forestEstimate_exact`).

## Upstream Carriers and Libraries Used

- **Mathlib**:
  - `Mathlib.Combinatorics.Graph.Basic` (`Graph` incidence bridge via `CGraph.toMathlibGraph`)
  - `Mathlib.Combinatorics.SimpleGraph.{Basic,Acyclic}` (`SimpleGraph`, `SimpleGraph.IsAcyclic` via `CGraph.toSimpleGraph` and `RootedForest.isAcyclic`)
  - `Mathlib.ModelTheory.{Syntax,Semantics}` (`FirstOrder.Language`, `FirstOrder.Language.Term`, `FirstOrder.Language.Structure`, `Term.realize`)
  - `Mathlib.Data.ENat.Lattice` (`ℕ∞`), `Mathlib.Logic.Relation` (`Relation.ReflTransGen`), `Mathlib.Data.Finset.Card`
- **CslibFrontier (`cslib-frontier`)**:
  - `CslibFrontier.Algorithms.Lean.Dijkstra.Client` (`Cslib.Algorithms.Lean.Dijkstra.ListGraphInstance`, `dijkstra_list_correct`) — bridged to c-graph weighted shortest paths in `TreeOpt.lean` (`CGraph.dijkstra_computes_weightedDist`).
  - `CslibFrontier.DataStructure.DisjointSet.Spec` (`Cslib.DataStructure.DisjointSet.spanningForestEdges`) — bridged to reduced spanning forest extraction in `ReducedForest.lean` (`spanningForest_reduces_cgraph`).
  - `CslibFrontier.DataStructure.DisjointSet.UnionFind` (`UnionFind.run_correct`) and `CslibFrontier.DataStructure.DisjointSet.Tarjan` (`Tarjan.tarjan_run_correct`) — bridged in `ReducedForest.lean` and `ForestEstimate.lean` (`unionFind_nlogn_bound`, `unionFind_tarjan_alpha_bound`).

## Formalized Definitions, Algorithms, and Theorems

| Source Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2209_03398.*`) |
| :--- | :--- |
| Congruence closure & first-order soundness (`L699-706`) | `TermCongruenceClosure`, `TermCongruenceClosure.realize_eq`, `CGraph.TermSound`, `CGraph.TermSound.realize_eq_of_eConnected` |
| Section 2 running example (`L708-730, 781-816`) | `ExampleLang`, `runningExampleG`, `runningExample_termSound`, `runningExample_dag_lt_tree` |
| Section 3.1 triangle c-graph vs. spanning tree (`L941-943`) | `triangleG`, `triangleSpanTree`, `triangle_cgraph_vs_spanningTree` |
| Definition 1: C-graph `(G, j)` (`L953-960`) | `Justification`, `CGraph`, `CGraph.Links`, `CGraph.toMathlibGraph`, `CGraph.toSimpleGraph` |
| Figure 2 example `a + 0 + 0 = a` (`L975-986`) | `fig2G`, `fig2_example` |
| Definition 2: Valid edge (`L993-999`) | `CGraph.ValidEdge`, `CGraph.validEdge_of_eq`, `CGraph.validEdge_cong_iff`, `CGraph.IsValidCGraph` |
| Definition 3: E-connectivity (`L1001-1005`) | `CGraph.EConnected`, `CGraph.eConnected_iff_reflTransGen_validEdge`, `CGraph.eConnected_iff_nonempty_proofTree`, `CGraph.eConnected_iff_stratified` |
| Definition 4: DAG size `\|E \ C\|` & weighted variant (`L1018-1031`) | `CGraph.dagSize`, `CGraph.dagSize_eq_card_nonCongEdges`, `CGraph.weightedDagSize`, `CGraph.weightedDagSize_one` |
| Figure 3 ILP & `ℓ` bound (`L1036-1078`) | `LiteralILPSolution`, `literalBigM`, `literalILP_isEmpty`, `literalBigM_lt_minTreeSize_zero_cong`, `literalBigM_lt_minTreeSize_one_cong`, `repairedBigM`, `RepairedILPSolution`, `RepairedILPSolution.exists_subCGraph_le`, `exists_repairedILP_of_subCGraph`, `repairedILP_minObjective_eq` |
| Definition 5: Valid sub-c-graph (`L1095-1099`) | `CGraph.IsSubCGraph`, `CGraph.isSubCGraph_iff` |
| Definition 6: Minimum DAG Size Problem (`L1104-1108`) | `CGraph.IsMinDagSize`, `CGraph.minDagSize`, `CGraph.exists_minDagSize` |
| Definition 7: Proof tree & tree size (`L1159-1166`) | `ProofTree`, `ProofTree.treeSize`, `ProofTree.strictSize`, `ProofTree.IsAcyclic`, `ProofTree.exists_isAcyclic_le`, `CGraph.exists_proofTree_bounds`, `CGraph.minStrictSize_lt_exp_bound`, `CGraph.minTreeSize_le_exp_bound` |
| Tree size upper-bounds DAG size (`L1168-1172`) | `CGraph.dagSize_withEdges_le_treeSize`, `CGraph.minDagSize_le_minTreeSize` |
| Definition 8: Minimum Tree Size Problem (`L1182-1186`) | `CGraph.minTreeSize`, `CGraph.IsMinTreeSize`, `CGraph.exists_minTreeSize_solution` |
| Figure 4 `TreeOpt` algorithm & convergence (`L1188-1256`) | `CWalk`, `CGraph.weightedDist`, `CGraph.treeOptWeights`, `CGraph.optimalTreeSize`, `CGraph.treeOptWeights_antitone`, `CGraph.weightedDist_treeOptWeights_eq_minTreeSizeDepth`, `CGraph.treeOptWeights_fixedPoint`, `CGraph.optimalTreeSize_eq_minTreeSize`, `CGraph.dijkstra_computes_weightedDist` |
| Section 4.1 `TreeOpt` complexity bounds (`L1258-1265`) | `treeOptShortestPathCalls`, `treeOpt_sparse_bound_n3`, `treeOpt_apsp_bound_n5`, `treeOpt_dense_product_exceeds_n5` |
| Section 5.1 non-optimality of `greedy` with forest estimates (`L1279-1280`) | `greedy_not_optimal` |
| Figure 5 `greedy` algorithm, termination, soundness, optimality, complexity (`L1282-1356`) | `GreedyState`, `greedyProcessWalk`, `greedyLoop`, `greedy`, `greedy_todo_empty`, `greedy_steps_le`, `greedy_sound`, `greedy_optimal_of_exact_estimates`, `greedy_optimal_of_pos_fuel`, `exists_exact_oracle_greedy_optimal`, `greedy_unbounded_work_bound`, `greedy_bounded_work_bound` |
| Section 5.2 reduced spanning forest & LCA tree-size formula (`L1358-1404`) | `RootedForest`, `RootedForest.isAcyclic`, `RootedForest.lca`, `RootedForest.treeSize`, `RootedForest.treeSize_eq_rootSize_sub`, `RootedForest.treeSize_eq_minTreeSize`, `RootedForest.pairRank_lt_of_mem_pathEdges`, `spanningForest_reduces_cgraph` |
| Figure 6 weighted union-find estimator & complexity (`L1406-1511`) | `literalPathCompress_wrong`, `literalWhileLoop_stuck`, `literalLinkBeforeTraverse_corrupts_size`, `UFState`, `RootedForest.ufFind`, `RootedForest.ufLink`, `RootedForest.traverse`, `RootedForest.estimateAll`, `RootedForest.estimateAll_correct`, `unionFind_nlogn_bound`, `unionFind_tarjan_alpha_bound`, `greedy_with_forestEstimates_sound` |
| Figure 5 reduced-forest on-path congruence example (`L1381-1388, 1478-1488`) | `fig5Forest`, `fig5RootedForest`, `fig5_forestEstimate_exact` |

## Formalization Notes

During formalization of `arXiv:2209.03398`, three minor presentation discrepancies were identified in the compiled LaTeX source (`main.tex`). In each case we formalize both a witness demonstrating the literal discrepancy under standard Lean axioms and a faithful repair restoring all intended results of the paper.

1. **Figure 3 ILP constraints and big-M constant (`main.tex:1036–1078`)**:
   - In the displayed ILP of Figure 3, constraint `P[i, k, j] ≤ V[i, j]` (`main.tex:1047`) indexes `V` by `(i, j)` rather than the first hop `(i, k)`, and the connectivity recurrence `C[i, j] = ∑_k P[i, k, j]` (`main.tex:1049–1050`) omits the reflexive base case `C[j, j] = 1` (together with `M[i, j, l, r] ≤ C[l, r]` and strict depth increase `D[i, j] ≥ D[l, r] + 1`). Under the literal equations, `C[i, j] = 0` is forced for all pairs on every c-graph, making the literal constraint system infeasible whenever `s ≠ t` (verified unconditionally by `Papers.arxiv_2209_03398.literalILP_isEmpty`).
   - Additionally, the big-M constant `ℓ = |C|^{|C|+1} |E|` (`main.tex:1074`) underestimates the longest acyclic proof length when `|C| = 0` (where `ℓ = 0` while a single-edge proof has length `1`; `Papers.arxiv_2209_03398.literalBigM_lt_minTreeSize_zero_cong`) and when `|C| = 1, |E| = 3` (where `ℓ = 3` while a valid proof has minimum tree size `4`; `Papers.arxiv_2209_03398.literalBigM_lt_minTreeSize_one_cong`).
   - **Repair**: `Papers.arxiv_2209_03398.RepairedILPSolution` corrects `P[i, k, j] ≤ V[i, k]`, adds the reflexive base case `C[j, j] = 1`, bounds `M[i, j, l, r] ≤ C[l, r]` with strict congruence depth increase `D[i, j] ≥ D[l, r] + 1`, and uses `repairedBigM = 2 * 2^|C| * (|E \ C| + 1)` justified by the universal bound `CGraph.minStrictSize_lt_exp_bound`. Soundness, completeness, and exact optimality equivalence with Definition 6 are proved in `RepairedILPSolution.exists_subCGraph_le`, `exists_repairedILP_of_subCGraph`, and `repairedILP_minObjective_eq`.

2. **Section 4.1 `TreeOpt` dense-graph running-time factorization (`main.tex:1258–1265`)**:
   - Section 4.1 writes that `TreeOpt` is bounded by `O(|C|^2 |E|)` from `|C|^2` calls to shortest path and concludes `O(n^5)` overall. When `|C|` is quadratic in `n` (e.g., `|C| = n(n-1)/2` on a dense graph), the product `|C|^2 |E|` grows as `Ω(n^6)` rather than `O(n^5)` (`Papers.arxiv_2209_03398.treeOpt_dense_product_exceeds_n5`).
   - **Repair**: The paper's intended `O(n^5)` complexity holds directly by running an `O(n^3)` all-pairs shortest-path (APSP) pass once per outer iteration (`≤ |C| ≤ n^2` passes; `Papers.arxiv_2209_03398.treeOpt_apsp_bound_n5`), and the `O(n^3)` bound holds whenever `|C| = O(n)` (`Papers.arxiv_2209_03398.treeOpt_sparse_bound_n3`).

3. **Figure 6 weighted union-find tree-size estimation pseudocode (`main.tex:1406–1436`)**:
   - In `path_compress` (`main.tex:1410–1414`), `parent[vertex] = parent[parent[vertex]]` is assigned before `size[vertex] += size[parent[vertex]]`, causing `size[vertex]` to add the root's size (`0`) instead of the old parent's accumulated size (`Papers.arxiv_2209_03398.literalPathCompress_wrong`).
   - In `traverse_to_ancestor` (`main.tex:1416–1423`), the parameter is named `v` while the body uses `vertex`, and the `while parent[vertex] != ancestor` loop neither compresses nor advances `vertex`, so the loop makes no progress (`Papers.arxiv_2209_03398.literalWhileLoop_stuck`). Moreover, setting `parent[edge.start] = edge.end` before recursing on `traverse(j(edge))` (`main.tex:1420–1422`) prematurely links the edge and corrupts intermediate root sizes when `j(edge)` visits vertices in the subtree (`Papers.arxiv_2209_03398.literalLinkBeforeTraverse_corrupts_size`).
   - In `traverse` (`main.tex:1425–1436`), compressing `start`, `end`, and `ancestor` after the two `traverse_to_ancestor` calls is needed so `size[start] + size[end] - 2 * size[ancestor]` reflects the newly linked path weights.
   - **Repair**: `Papers.arxiv_2209_03398.RootedForest.{ufFind, ufLink, traverseToAncestorAux, traverse, estimateAll}` saves the old parent before compressing, recurses on `j(edge)` before linking `edge` with its computed `edgeSize`, advances along the uncompressed parent chain using `ufFind`, and compresses after both traversals. Full exactness (`treeSize = F.minTreeSize`), `unionCount ≤ |E(F)|`, and linear operation bounds are proved in `RootedForest.estimateAll_correct`, integrated with `greedy` in `greedy_with_forestEstimates_sound`.
