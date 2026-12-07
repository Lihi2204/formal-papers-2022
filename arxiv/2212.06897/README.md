# Formalization of `arxiv-2212.06897`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Paper**: Alexandr Kostochka, Ruth Luo, and Grace McCourt, *On a property of $2$-connected graphs and Dirac's Theorem* (`arXiv:2212.06897v2`, `diracnote4.tex`, updated 2023-08-23; published in *Discrete Mathematics* **347** (2024), 114153).

## Source & Attribution

- **Title**: *On a property of $2$-connected graphs and Dirac's Theorem*
- **Author(s)**: Alexandr Kostochka, Ruth Luo, Grace McCourt
- **Copyright**: Copyright © 2022–2023 Alexandr Kostochka, Ruth Luo, Grace McCourt (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.06897 (`arXiv:2212.06897v2`, updated 2023-08-23; DOI: https://doi.org/10.1016/j.disc.2024.114153); arXiv math.CO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

Exported via [`Papers/arxiv_2212_06897.lean`](Papers/arxiv_2212_06897/) (`Papers.arxiv_2212_06897`), modeling every graph, walk, path, cycle, cut-vertex, connectivity condition, and degree invariant directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` `SimpleGraph` carriers, with all paper-specific definitions and theorem recalls isolated strictly inside `namespace Papers.arxiv_2212_06897`.

### Reusable `PaperLib` Foundations

The general, paper-independent graph-theoretic definitions and theorems are formalized in reusable, universe-polymorphic `PaperLib` leaf modules:

1. **`PaperLib/Combinatorics/SimpleGraph/AlignedPaths.lean`**: walk alignment (`SimpleGraph.Walk.IsAlignedWith`), endpoint-general internal disjointness (`SimpleGraph.Walk.AreInternallyDisjoint`), their `List.idxOf`, reversal, homomorphism, and isomorphism APIs, and the `2`-vertex-connected aligned-paths theorem (`SimpleGraph.IsVertexConnected.exists_aligned_internallyDisjoint_paths`).
2. **`PaperLib/Combinatorics/SimpleGraph/TwoConnectedPaths.lean`**: Whitney's `2`-vertex-connectivity characterization (`SimpleGraph.whitney_isVertexConnected_two_iff`) together with `2`-vertex-connected and component-sharp cut-vertex-free forms of Dirac's aligned-paths lemma and prescribed-neighbor corollary.
3. **`PaperLib/Combinatorics/SimpleGraph/LollipopCycles.lean`**: unrooted and rooted lollipop subgraphs (`SimpleGraph.Walk.IsLollipop`, `SimpleGraph.Lollipop`), their strict lexicographic order (`SimpleGraph.Lollipop.BetterThan`), and existence of an optimal lollipop in finite `2`-vertex-connected graphs (`SimpleGraph.IsVertexConnected.exists_not_betterThan_lollipop`).
4. **`PaperLib/Combinatorics/SimpleGraph/DiracLongCycle.lean`**: Dirac's long cycle theorem in `2`-vertex-connected finite graphs across `Fintype.card`, `Nat.card`, decidability-free `ncard`, and `minDegree` formulations.

### Paper Modules (`Papers.arxiv_2212_06897`)

1. **[`Papers/arxiv_2212_06897/Defs.lean`](Papers/arxiv_2212_06897/Defs.lean)**:
   - Transparent recalls `IsAlignedWith`, `AreInternallyDisjoint`, `IsLollipop`, `Lollipop`, and `Lollipop.BetterThan` inside `Papers.arxiv_2212_06897`.
   - Finite graphs and spanning paths for the `3`-connected, cycle, and bowtie constructions: `kostochkaThreeConnGraph`, `kostochkaSpinePath`, `cycleSpanningPath`, and `bowtieFiveGraph`.

2. **[`Papers/arxiv_2212_06897/AlignedPaths.lean`](Papers/arxiv_2212_06897/AlignedPaths.lean)**:
   - **Theorem 1 (`diracnote4.tex`, lines 82–84)**: `Papers.arxiv_2212_06897.whitney_isVertexConnected_two_iff` — Whitney's characterization of `2`-vertex-connected graphs on `3 ≤ ENat.card V`.
   - **Lemma 5 (`diracnote4.tex`, lines 116–123 & Section 2.1, lines 188–206)**: `Papers.arxiv_2212_06897.exists_aligned_internallyDisjoint_paths` — for any path `P` from `x` to `y` in a `2`-vertex-connected graph `G` (arbitrary, possibly infinite vertex type `V`) and any `z : V`, there exist internally disjoint paths `P₁ : G.Walk x z` and `P₂ : G.Walk x y` both aligned with `P` (aligned paths defined at line 90).
   - **Lemma 2 (`diracnote4.tex`, lines 94–97) & Corollary 3 (`diracnote4.tex`, lines 101–105)**: proved in `2`-vertex-connected form (`exists_two_aligned_internallyDisjoint_paths_2connected`, `exists_two_aligned_internallyDisjoint_paths_mem_2connected`) and in component-sharp cut-vertex-free form (`exists_two_aligned_internallyDisjoint_paths_of_not_isCutVertex`, `exists_two_aligned_internallyDisjoint_paths_mem_of_not_isCutVertex`), paired with compiling counterexamples on `K₂` (`exists_path_not_exists_two_paths_top_fin_two`) and `K₂ ⊔ K₃` (`exists_path_not_exists_two_paths_sum_fin_two_fin_three`) documented under `## Formalization Notes` below, plus the unconditional non-vacuity witness `nonvacuity_aligned_paths_and_whitney`.

3. **[`Papers/arxiv_2212_06897/Counterexamples.lean`](Papers/arxiv_2212_06897/Counterexamples.lean)**:
   - **8-vertex `3`-connected counterexample (`diracnote4.tex`, commented-out remark at line 140)**: `kostochkaThreeConnGraph` on `Fin 8` (two `K₄` cliques `{0, 1, 4, 5}` and `{2, 3, 6, 7}` joined by a `3`-edge matching) is `3`-vertex-connected (`kostochkaThreeConnGraph_isVertexConnected_three`), yet admits no three internally disjoint `0`–`7` paths aligned with `kostochkaSpinePath` (`not_exists_three_aligned_internallyDisjoint_kostochkaThreeConnGraph`, `not_exists_three_aligned_areInternallyDisjoint_kostochkaThreeConnGraph`).
   - **Remark 5 (`diracnote4.tex`, line 178)**: `cycleGraph n` is `2`-vertex-connected for `3 ≤ n` (`cycleGraph_isVertexConnected_two`), yet for `4 ≤ n` (`not_exists_two_aligned_paths_cycleGraph`, `not_exists_two_aligned_areInternallyDisjoint_cycleGraph`) and in particular `5 ≤ n` (`not_exists_two_aligned_paths_cycleGraph_five`, `not_exists_two_aligned_areInternallyDisjoint_cycleGraph_five`) admits no two distinct (or internally disjoint) `0`–`2` paths aligned with `cycleSpanningPath`, with sharpness at `n = 3` (`exists_two_aligned_paths_cycleGraph_three`).

4. **[`Papers/arxiv_2212_06897/HigherConnectivityCounterexamples.lean`](Papers/arxiv_2212_06897/HigherConnectivityCounterexamples.lean)**:
   - **Remark 3 & Figure 1 (`diracnote4.tex`, lines 136–138)**:
     - `kostochkaKConnGraph k` on `Fin (2 * k)` (`A ∪ B` induces `K_{2k-2}`, `N(x) = A ∪ {b₁}`, `N(y) = B ∪ {a₁}`) and spanning path `kostochkaKConnSpinePath k` (`kostochkaKConnSpinePath_isPath`) are `k`-vertex-connected for every `k ≥ 2` (`kostochkaKConnGraph_isVertexConnected`), every aligned `x`–`y` path uses edge `xb₁` or edge `a₁y` (`kostochkaKConnGraph_mem_edge_of_isAlignedWith`, `kostochkaKConnGraph_mem_support_of_isAlignedWith`), so at most two internally disjoint `x`–`y` paths can be aligned (`not_exists_three_aligned_internallyDisjoint_kostochkaKConnGraph`, `not_exists_three_aligned_areInternallyDisjoint_kostochkaKConnGraph`).
     - Specializes at `k = 5` to Figure 1 (`kostochkaFiveConnGraph`, `kostochkaFiveConnGraph_isVertexConnected_five`, `not_exists_three_aligned_kostochkaFiveConnGraph`) and proves the full `k ≥ 1` statement (`exists_kConnected_not_exists_three_aligned_paths`, `exists_kConnected_not_exists_three_aligned_areInternallyDisjoint_paths`, using `K₂` at `k = 1`).

5. **[`Papers/arxiv_2212_06897/ZeroAlignedCounterexamples.lean`](Papers/arxiv_2212_06897/ZeroAlignedCounterexamples.lean)**:
   - **Remark 4 & Figure 2 (`diracnote4.tex`, lines 162–176)**:
     - `kostochkaZeroAlignedGraph k` on `Fin 2 ⊕ (Fin (2 * k) × Fin k)` (`2k` column cliques `K_k` linked by `k` horizontal row paths `kostochkaZeroAlignedRowPath`) is `k`-vertex-connected (`kostochkaZeroAlignedGraph_isVertexConnected`), and every family of `k` internally disjoint `x`–`y` paths must be a permutation of the `k` row paths (`kostochkaZeroAlignedGraph_unique_paths`).
     - At `k = 3`, `kostochkaZeroAlignedThreeGraph` (`H₃`, `kostochkaZeroAlignedThreeGraph_isVertexConnected_three`) together with the exact `20`-vertex path `P₀` (`kostochkaZeroAlignedSpineThree`, `kostochkaZeroAlignedSpineThree_isPath`) satisfies `not_isAlignedWith_rowPath_kostochkaZeroAlignedSpineThree`, hence zero paths in any internally disjoint triple are aligned with `P₀` (`zero_aligned_of_three_internallyDisjoint_kostochkaZeroAlignedThreeGraph`, `zero_aligned_of_three_areInternallyDisjoint_kostochkaZeroAlignedThreeGraph`).
     - For every `k ≥ 3`, `kostochkaZeroAlignedSpine k hk` (`kostochkaZeroAlignedSpine_isPath`, `not_isAlignedWith_rowPath_kostochkaZeroAlignedSpine`) witnesses the general answer "zero" (`exists_kConnected_zero_aligned_menger_paths`, `exists_kConnected_zero_aligned_areInternallyDisjoint_paths`).

6. **[`Papers/arxiv_2212_06897/DiracLongCycle.lean`](Papers/arxiv_2212_06897/DiracLongCycle.lean)**:
   - **Lollipops & lexicographic optimality (`diracnote4.tex`, Section 2.2, lines 216–225 & Figure 3)**: `exists_not_betterThan_lollipop` — existence of a best lollipop in every finite `2`-vertex-connected graph.
   - **Theorem 4 (`diracnote4.tex`, lines 109–111 & Section 2.2, lines 211–264)**: Dirac's long cycle theorem in `2`-vertex-connected finite graphs (`dirac_exists_isCycle_min_card_two_mul_le_length`, `dirac_exists_isCycle_min_card_two_mul_le_length_of_forall_le_ncard`, `dirac_exists_isCycle_min_card_two_mul_minDegree_le_length`, `dirac_exists_isCycle_min_natCard_two_mul_le_length`).
   - **Intended-domain sharpness & non-vacuity benchmarks**:
     - `completeBipartiteGraph (Fin 2) (Fin 3)` (`K_{2,3}`): `2`-vertex-connected, order `5`, `minDegree = 2`, maximum cycle length `4 = min 5 (2 * 2) < 5` (non-Hamiltonian extremal tightness), plus `nonvacuity_dirac_and_lollipop`.
     - `bowtieFiveGraph` on `Fin 5`: connected, order `5`, `minDegree = 2`, cut-vertex at `0`, every cycle of length `3 < min 5 (2 * 2) = 4` (indispensability of `2`-vertex-connectivity).

## Formalization Notes

- **Unguarded cut-vertex-free hypothesis on `K₂` components in historical Lemma 2 and Corollary 3 (`diracnote4.tex`, lines 94–97 and lines 101–105, `arXiv:2212.06897v2`, quoting Dirac 1952)**:
  - In standard simple-graph terminology (`SimpleGraph.IsCutVertex`, matching Whitney's Theorem 1 at `diracnote4.tex`, lines 82–84, which explicitly requires $|V(G)| \ge 3$), deleting any vertex from $K_2$ leaves a connected $1$-vertex graph, so $K_2$ has no cut vertices (`∀ v, ¬G.IsCutVertex v`), yet for its two distinct vertices $x = 0 \ne 1 = y$ the single edge $W = 01$ (with $z = 1 \in V(W)$ adjacent to $x = 0$) is the unique $x,y$-path. Even adding $|V(G)| \ge 3$ without connectedness does not suffice, as the $5$-vertex disjoint union $G = K_2 \sqcup K_3$ has $|V(G)| = 5 \ge 3$ and no cut vertices while its $K_2$ component still admits only one $x,y$-path.
  - Both unguarded statements are formally disproved under standard Lean axioms in `Papers/arxiv_2212_06897/AlignedPaths.lean`:
    - `Papers.arxiv_2212_06897.exists_path_not_exists_two_paths_top_fin_two` (on `⊤ : SimpleGraph (Fin 2)`),
    - `Papers.arxiv_2212_06897.exists_path_not_exists_two_paths_sum_fin_two_fin_three` (on `(⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3))`).
  - Both results are proved in sharp repaired form requiring that the connected component of $x$ and $y$ contain at least one third vertex (`∃ u : V, u ≠ x ∧ u ≠ y ∧ G.Reachable x u`, without assuming global connectedness or finiteness of $V$):
    - `Papers.arxiv_2212_06897.exists_two_aligned_internallyDisjoint_paths_of_not_isCutVertex` (Lemma 2),
    - `Papers.arxiv_2212_06897.exists_two_aligned_internallyDisjoint_paths_mem_of_not_isCutVertex` (Corollary 3, generalized to arbitrary neighbors $z$ of $x$),
    as well as in `2`-vertex-connected form (`G.IsVertexConnected 2`):
    - `Papers.arxiv_2212_06897.exists_two_aligned_internallyDisjoint_paths_2connected` (Lemma 2),
    - `Papers.arxiv_2212_06897.exists_two_aligned_internallyDisjoint_paths_mem_2connected` (Corollary 3, generalized to arbitrary neighbors $z$ of $x$),
    together with the standing-hypothesis non-vacuity witness `Papers.arxiv_2212_06897.nonvacuity_aligned_paths_and_whitney` on `K₄`.
  - The paper's own main technical contribution, **Lemma 5** (`diracnote4.tex`, lines 116–123), explicitly assumes a `2`-connected graph (`G.IsVertexConnected 2`), which implies $|V(G)| \ge 3$ and connectedness, and therefore holds verbatim (`Papers.arxiv_2212_06897.exists_aligned_internallyDisjoint_paths`), as do **Theorem 4** (`diracnote4.tex`, lines 109–111) and all downstream results.
- **Remark 3 (`diracnote4.tex`, lines 136–138, `arXiv:2212.06897v2`)**:
  - Line 136 briefly writes "no $3$ $x,y$-paths aligned with $P$", while line 138 explicitly clarifies the intended conclusion: "Hence $G_k$ has at most $2$ internally disjoint paths aligned with $P$" (for example, in $G_2 = K_4 - xy$, the three distinct paths $x,b_1,y$, $x,a_1,y$, and $x,b_1,a_1,y$ are all aligned with $P = x,b_1,a_1,y$, though at most two are pairwise internally disjoint; and for $k = 1$, $K_2$ witnesses the `k = 1` case directly, whereas $G_k$ requires $k \ge 2$ so $A$ and $B$ are nonempty). The Lean theorems formalize both `k ≥ 2` on `kostochkaKConnGraph k` and the full `k ≥ 1` statement in `Papers.arxiv_2212_06897.exists_kConnected_not_exists_three_aligned_paths`.
