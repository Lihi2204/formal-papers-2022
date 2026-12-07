# Formalization of `arXiv:2201.10049`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical formulations, algorithms, correctness proofs,
and `O(|V|²)` Word-RAM complexity analysis from Yuxuan Wang, Jinyao Xie, Jiongzhi Zheng, and
Kun He, *"An Efficient Algorithm for the Partitioning Min-Max Weighted Matching Problem"*
(`arXiv:2201.10049`).

## Source & Attribution

- **Title**: *An Efficient Algorithm for the Partitioning Min-Max Weighted Matching Problem*
- **Author(s)**: Yuxuan Wang, Jinyao Xie, Jiongzhi Zheng, Kun He
- **Copyright**: Copyright © 2022 Yuxuan Wang, Jinyao Xie, Jiongzhi Zheng, Kun He (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.10049 (`arXiv:2201.10049v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live in `namespace Papers.arxiv_2201_10049` and are re-exported by
`Papers/arxiv_2201_10049.lean`. The formalization builds directly on upstream bipartite matching,
Hungarian algorithm, and Word-RAM verification libraries from `CslibFrontier`
(`CslibFrontier.Algorithms.Lean.MaxFlow.{BipartiteMatching,AugmentingPath,WeightedMatching,Hungarian}`
and `CslibFrontier.Algorithms.WordRAM.Hungarian.{MemLayout,Init,Argmin,Dual,Extend,Augment,Programs}`)
together with `Mathlib`.

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2201_10049/Defs.lean` | Section 3 PMMWM combinatorial model and binary ILP formulation, single-partition (`m = 1`) reduction to minimum-weight matching, infeasibility disproof of literal ILP constraint (3), Section 5.1 Definitions 5.1–5.4, and primal-dual weak duality / complementary slackness / optimality. |
| `Papers/arxiv_2201_10049/KM.lean` | Executable Kuhn–Munkres algorithm (Algorithms 1–3) over general finite square bipartite graphs (complete or sparse) and any ordered additive commutative group `α`, with full loop-invariant correctness and exact dual-sum decrease per dual update. |
| `Papers/arxiv_2201_10049/KMM.lean` | Incremental KM-M algorithm (Algorithm 4), proof of Theorem 5.1 (general edge-weight decrease, minimum-cost edge-weight increase, and the `10² c_max` update), direct bridge to `CslibFrontier`'s `hgPhase`, Section 6.1 rectangular-to-square zero-padding reduction, unpadded `2 × 3` counterexample witness, and unconditional non-degenerate domain witnesses. |
| `Papers/arxiv_2201_10049/WordRAMComplexity.lean` | Executable Word-RAM implementation of KM-M built on `CslibFrontier.Algorithms.WordRAM.Hungarian`, proving exact `O(n²)` time `kmMTime n = 99 * n ^ 2 + 69 * n + 33` and `n * kmMTime n ≤ hungarianTime n` relative to the `O(n³)` full Hungarian solver. |

## Formalized Results

### Section 2–3: Problem Formulation & Binary ILP

| Source Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2201_10049.*`) |
| --- | --- |
| Weighted bipartite PMMWM instance, bounded `m`-partition, `U`-saturating matching, evaluation `f(P, Π)` (`main.tex:302-307`) | `PMMWMInstance`, `BoundedPartition`, `IsUSaturatingMatching`, `IsUSaturatingMatching.isMaxMatching`, `partitionWeight`, `pmmwmObjective`, `IsOptimalPMMWMSolution` |
| Single-partition reduction (`m = 1`) to minimum-weight matching (`main.tex:292`) | `pmmwmObjective_one`, `isOptimalPMMWMSolution_one_iff` |
| Repaired binary ILP `(1), (2), (4)` and exact equivalence with combinatorial PMMWM (`main.tex:314-328`) | `IsFeasiblePMMWMILP`, `ilpPartitionWeight`, `ilpObjective`, `pmmwmIndicator`, `isFeasiblePMMWMILP_pmmwmIndicator`, `pmmwm_ilp_equiv_combinatorial` |
| Infeasibility of literal ILP constraint (3) (`main.tex:325`) | `IsLiteralPMMWMILP`, `literalPMMWMILP_infeasible_of_deg_ge_two`, `literalPMMWMILP_infeasible_K22` |

### Section 5.1: Definitions 5.1–5.4, Primal-Dual Optimality, and KM (Algorithms 1–3)

| Source Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2201_10049.*`) |
| --- | --- |
| Definition 5.1 — Alternating Path (`main.tex:469-471`) | `IsAlternatingVertexPath`, `IsAlternatingPath` |
| Definition 5.2 — Augmenting Path (`main.tex:473-475`) | `IsAugmentingPath` (re-exporting `Cslib.Algorithms.Lean.MaxFlow.IsAugmentingPath`), `isAugmentingPath_iff_alternating_ends_free` |
| Definition 5.3 — Feasible Label (`main.tex:477-479`) | `IsFeasibleLabel`, `isFeasibleLabel_iff_isFeasiblePotential_neg`, `isFeasibleLabel_neg_iff_isFeasiblePotential` |
| Definition 5.4 — Equivalence Subgraph (`main.tex:481-483`) | `equivalenceSubgraph`, `equivalenceSubgraph_eq_true_iff`, `isPerfectMatching_of_equivalenceSubgraph` |
| Primal-dual weak duality & complementary slackness (`main.tex:656-660`) | `matchingWeight`, `IsMaxWeightPerfectMatching`, `matchingWeight_le_label_sum`, `matchingWeight_eq_label_sum_iff`, `isMaxWeightPerfectMatching_of_equivalenceSubgraph` |
| Algorithms 1–3 (`KM`, `MATCH`, `FINDPATH`) & dual-sum decrease (`main.tex:489-573`, `677`) | `kmAlgorithm`, `kmMinCost`, `kmMatch`, `kmDual_label_sum`, `kmMatch_spec`, `kmAlgorithm_correct`, `kmMinCost_correct` |

### Section 5.2 & 6.1: KM-M Algorithm (Algorithm 4), Theorem 5.1, Padding, and `O(n²)` Complexity

| Source Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2201_10049.*`) |
| --- | --- |
| Algorithm 4 (`KM-M`) (`main.tex:580-610`) | `updateEdgeWeight`, `unmatchLeft`, `kmMRematch`, `kmM` |
| Proof of Theorem 5.1, Step 1: preserved dual feasibility after unmatching (`main.tex:673`) | `kmOuter_unmatchLeft_of_weight_decrease` |
| Proof of Theorem 5.1, Step 2: monotonicity of optimal weight under edge-weight decrease (`main.tex:677`) | `maxWeightPerfectMatching_le_of_edge_decrease`, `minCostPerfectMatching_ge_of_edge_increase` |
| **Theorem 5.1** — Correctness of KM-M (`main.tex:666-680`) | `kmM_correct_maxWeight`, `kmM_correct_minCost`, `kmM_correct_hundred_cmax`, `kmM_after_kmMinCost_hundred_cmax`, `kmM_hgPhase_correct` |
| Section 6.1 rectangular-to-square zero-padding reduction (`main.tex:689`) | `padRectGraph`, `padRectCost`, `restrictPadMatching`, `restrictPadMatching_spec`, `exists_padMatching_of_isUSaturating`, `rectangular_to_square_padding_minCost` |
| Section 5.2 `O(n²)` single-iteration time complexity vs `O(n³)` full KM (`main.tex:587`) | `colShiftCost`, `kmMPhaseCode`, `kmMWordRAMCode`, `kmMTime`, `exec_kmMWordRAMCode`, `mul_kmMTime_le_hungarianTime` |
| Unconditional non-degenerate intended-domain witnesses | `kmM_sparse_3x3_witness`, `pmmwm_nonvacuity_witness` |

## Scope and Implementation Notes

- **Cost negation and Algorithm 4 branch structure**: Following `main.tex:467` and `main.tex:673`,
  minimum-weight matching on nonnegative costs `c` is performed by negating weights (`-c`) inside
  the maximum-weight KM solver (`kmMinCost`, `kmM_correct_minCost`, `kmM_correct_hundred_cmax`).
  In Algorithm 4 (`main.tex:598-606`), the prose (`main.tex:585-587`) explains that when `Π ≠ ∅`,
  KM-M removes `e_{uv}` and rematches only `u` (whereas the full `For u ∈ U` loop belongs to the
  `Π = ∅` initialization branch); `kmM` implements this intended branching, matching the `O(n²)`
  runtime analysis (`exec_kmMWordRAMCode`, `mul_kmMTime_le_hungarianTime`).
- **Word-RAM `O(n²)` realization**: Upstream `CslibFrontier`'s `HgOuterBound` invariant requires
  unmatched right vertices to have zero potential (`z[v] = 0`). To preserve this invariant after
  unmatching `(u, v)` without rescanning all `n` rows, `kmMWordRAMCode` shifts column `v` of the
  cost matrix by `d = (-z[v]).toNat` (`colShiftCost`), which preserves minimum-cost perfect
  matchings (`isMinCostPerfectMatching_colShiftCost_iff`) in `9 * n + 3` instructions before
  running one Hungarian phase (`99 * n ^ 2 + 60 * n + 17` instructions), giving exact total time
  `kmMTime n = 99 * n ^ 2 + 69 * n + 33` and `n * kmMTime n ≤ hungarianTime n`.
- **Empirical experiments**: Section 4 (heuristic `MP_LS` local-search outline) and Section 6
  (C++ benchmark timings and tables on `BPS70`/`BPS80`/`RAND`/`SPARSE` datasets) are empirical
  evaluations without mathematical theorem statements; the mathematical reduction in Section 6.1
  (`main.tex:689`) is formalized in `KMM.lean`.

## Formalization Notes

1. **Section 3 binary ILP constraint (3) (`main.tex:325`, `arXiv:2201.10049`)**:
   In the displayed binary ILP (`main.tex:321-327`), constraint (3) is written as
   `∑_{k=1}^m z_{uvk} = 1` for every edge `e_{uv} ∈ E`, while constraint (1) requires
   `∑_{k=1}^m ∑_{v ∈ V} z_{uvk} = 1` for every `u ∈ U`. Whenever some vertex `u ∈ U` has degree
   at least `2` in `G`, summing constraint (3) over the neighbors of `u` gives `≥ 2`, directly
   contradicting constraint (1). In fact, once `z_{uvk} ∈ {0, 1}` is indexed by edges and parts,
   constraints (1), (2), and (4) alone already force each `u ∈ U` to belong to a unique matching
   edge and a unique partition `U_k`.
   - Compiling disproofs under standard Lean axioms:
     `Papers.arxiv_2201_10049.literalPMMWMILP_infeasible_of_deg_ge_two` (for any graph having a
     left vertex of degree `≥ 2`) and `Papers.arxiv_2201_10049.literalPMMWMILP_infeasible_K22`
     (concrete `K_{2,2}` instance with `m = 2`, `ū = 2`).
   - Repaired formulation and exact equivalence with the combinatorial PMMWM model:
     `Papers.arxiv_2201_10049.IsFeasiblePMMWMILP` and
     `Papers.arxiv_2201_10049.pmmwm_ilp_equiv_combinatorial`.

2. **Theorem 5.1 square-graph requirement (`main.tex:666-669` vs. `main.tex:303`, `arXiv:2201.10049`)**:
   Section 3 allows rectangular bipartite graphs with `|U| = n₁ ≤ n₂ = |V|` (`main.tex:303`),
   while the proof of Theorem 5.1 (`main.tex:658-660`, `673`) relies on complementary slackness
   for a *perfect* matching (`|U| = |V|`), and Section 6.1 (`main.tex:689`) notes that `n₁ ≠ n₂`
   is first reduced to `n₁ = n₂` by zero-weight padding. On an **unpadded** rectangular graph with
   `n₁ < n₂`, literal Algorithm 4 can return a strictly suboptimal `U`-saturating matching:
   removing `e_{uv}` leaves right vertex `v` unmatched while its dual label `ex_v` may remain
   strictly positive (in maximization sign; or negative in minimization potential), violating the
   inequality complementary slackness condition `ex_v = 0` on unmatched right vertices.
   - Compiling counterexample witness under standard Lean axioms:
     `Papers.arxiv_2201_10049.unpadded_rectangular_kmM_suboptimal` constructs a `2 × 3` complete
     bipartite graph (`rectCounterCost` with positive integer costs in `[1, 100]`, `c_max = 100`)
     whose optimal KM state has `Π₀ = {(0, 0), (1, 1)}` (cost `6`) and `exV₀ = [4, 0, 0]`; after
     penalizing `(0, 0)` to `10² c_max = 10000`, removing `(0, 0)` and rematching `u = 0` via
     Algorithm 2 produces the tight matching `Π₁ = {(0, 2), (1, 1)}` of cost `15`, strictly worse
     than `Π* = {(0, 2), (1, 0)}` of cost `11`.
   - Under `|U| = |V|` (including any rectangular instance after Section 6.1's zero-padding
     reduction `Papers.arxiv_2201_10049.rectangular_to_square_padding_minCost`), Theorem 5.1
     holds unconditionally (`Papers.arxiv_2201_10049.kmM_correct_maxWeight`,
     `Papers.arxiv_2201_10049.kmM_correct_minCost`,
     `Papers.arxiv_2201_10049.kmM_correct_hundred_cmax`, and
     `Papers.arxiv_2201_10049.kmM_after_kmMinCost_hundred_cmax`).
