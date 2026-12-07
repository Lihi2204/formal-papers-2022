# Improved Combinatorial Approximation Algorithms for MAX CUT in Sparse Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Eiichiro Sato, *"Improved Combinatorial Approximation Algorithms for MAX CUT in Sparse Graphs"* (`arXiv:2202.13727`, 2022), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with explicit unit-cost algorithmic complexity bounds modeled in `Cslib.Algorithms.Lean.TimeM ℕ`.

## Source & Attribution

- **Title**: *Improved Combinatorial Approximation Algorithms for MAX CUT in Sparse Graphs*
- **Author(s)**: Eiichiro Sato
- **Copyright**: Copyright © 2022 Eiichiro Sato (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.13727 (`arXiv:2202.13727v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper introduces **tree-bipartite decomposition** (a linear-time vertex partition of a connected graph into trees inducing an odd cycle, cyclic bipartite graphs, and possibly one final tree) and uses it to construct combinatorial Max-Cut approximation algorithms for general and sparse graphs, resolving an open problem of Bazgan and Tuza (2008) by giving an $O(n)$-time $\frac{5}{6}$-approximation algorithm for subcubic graphs.

Every algorithm in the formalization (`buildTBD`, `maxCutThm1`, `solveEvenCycleFreeCut`, `maxCutThm2`, and `maxCutThm3`) is implemented explicitly as a computable `TimeM ℕ` procedure operating on adjacency lists (`AdjList G`), with both approximation guarantees and explicit linear / $O(nm)$ tick bounds proved formally.

## Main Results

All declarations live in `namespace Papers.arxiv_2202_13727` and are exported via `Papers/arxiv_2202_13727.lean`.

| Source item (`main.tex`) | Lean declaration(s) | Summary |
| :--- | :--- | :--- |
| Definition 1 (`main.tex:122-125`) | `IsIOCTree` | Tree inducing an odd cycle (IOC tree) |
| Definition 2 (`main.tex:129-131`) | `IsCBGraph` | Cyclic bipartite graph (CB graph) |
| Definition 3 (`main.tex:135-140`) | `IsTreeBipartiteDecomp` | Tree-bipartite decomposition of `G` |
| Lemma 1 (`main.tex:149-151`) | `buildTBD`, `lemma_1_tree_bipartite_decomp` | $O(m)$-time tree-bipartite decomposition (`≤ 239 * m` ticks) |
| Theorem 1 (`main.tex:172-174`) | `maxCutThm1`, `theorem_1_approx` | $O(m)$-time $(\frac{1}{2} + \frac{n-1}{2m})$-approximation (`≤ 322 * m` ticks) |
| Lemma 2 (`main.tex:210-215`) | `extendFromSuffixCut`, `lemma_2_even_cycle_suffix` | $O(m)$-time $(\frac{1}{2} + \frac{n}{2m})$-approximation from an exact max-cut on an even-cycle suffix |
| Lemma 3 (`main.tex:231-235`) | `lemma_3_strict_suffix_bound`, `lemma_3_strict_suffix_bound_of_tbd` | $O(m)$-time $(\frac{1}{2} + \frac{n}{2m})$-approximation when $\mathrm{mc}(G[H_{\ge i}]) < \lvert E(G[H_{\ge i}])\rvert - y$ |
| Lemma 4 (`main.tex:248-250`) | `solveEvenCycleFreeCut`, `lemma_4_even_cycle_free_cut` | $O(m)$-time decision and construction of a constrained $(m - y)$-cut on even-cycle-free graphs |
| Theorem 2 (`main.tex:202-204`) | `maxCutThm2`, `theorem_2_approx`, `theorem_2_approx_unified` | $O(nm)$-time $(\frac{1}{2} + \frac{n}{2m})$-approximation (`≤ 1600 * n * m` ticks; see Formalization Notes) |
| Corollary 1 (`main.tex:282-284`) | `corollary_1_max_degree`, `corollary_1_max_degree_unified` | $O(nm)$-time $(\frac{1}{2} + \frac{1}{\Delta})$-approximation for $\Delta \ge 2$ (see Formalization Notes) |
| Theorem 3 (`main.tex:288-290`) | `maxCutThm3`, `theorem_3_linear_sparse`, `theorem_3_linear_sparse_unified` | $O(n)$-time $(\frac{1}{2} + \frac{n}{2m})$-approximation for $m \le 2n$ (`≤ 1200 * n` ticks; see Formalization Notes) |
| Corollary 2 (`main.tex:310-312`) | `corollary_2_max_degree_four` | $O(n)$-time $\frac{3}{4}$-approximation for connected graphs with $\Delta \le 4$ |
| Corollary 3 (`main.tex:314-316`) | `corollary_3_subcubic` | $O(n)$-time $\frac{5}{6}$-approximation for connected subcubic graphs ($\Delta \le 3$) |

Concrete non-degenerate joint non-vacuity witnesses are provided by `nonvacuity_main_theorems_K4` (on $K_4$, jointly inhabiting Lemmas 1–3, Theorems 1–3, and Corollaries 1–3) and `nonvacuity_lemma_4_paw` (on the 4-vertex paw graph `pawGraph` with non-empty disjoint fixed sets `A = {0}` and `B = {1}`, inhabiting Lemma 4).

## Module Structure

- `Defs.lean`: Graph-theoretic definitions (`HasCycle`, `HasOddCycle`, `HasEvenCycle`, `oddCycleCount`, `IsCBGraph`, `IsIOCTree`, `IsTreeBipartiteDecomp`, `cutSize`, `cutSizeBool`, `maxCut`), `AdjList`, and `TimeM ℕ` RAM primitives.
- `GraphStructure.lean`: Connectivity, edge-count, and Max-Cut bounds, plus public tree and $\Delta = 1$ counterexamples.
- `EvenCycleFree.lean`: Ear Lemma, structural characterization of even-cycle-free graphs, and exact formula $\mathrm{mc}(G) = \lvert E(G)\rvert - y$.
- `DFS.lean`, `BipartiteAlg.lean`, `SubgraphAlg.lean`: Linear-time `TimeM ℕ` DFS, bipartiteness/odd-cycle detection, edge deletion, and masked induced-subgraph extraction.
- `DecompositionCore.lean`, `DecompositionInv.lean`, `Decomposition.lean`: Linear-time construction and proof of Lemma 1 (`buildTBD`, `lemma_1_tree_bipartite_decomp`).
- `GreedyCutCore.lean`, `GreedyCut.lean`: Reverse-order greedy cut extension and proofs of Theorem 1, Lemma 2, and Lemma 3.
- `EvenCycleFreeCutCore.lean`, `EvenCycleFreeCutBlock.lean`, `EvenCycleFreeCutForward.lean`, `EvenCycleFreeCut.lean`: Linear-time constrained Max-Cut DP on even-cycle-free graphs and proof of Lemma 4.
- `SparseApproxCore.lean`, `SparseApproxSplit.lean`, `SparseApproxBranches.lean`, `SparseApproxThm3.lean`, `SparseApprox.lean`: Suffix merging, graph splitting, branch solvers, proofs of Theorems 2–3 and Corollaries 1–3, and non-vacuity witnesses.

## Formalization Notes

1. **Trees in Theorems 2 and 3 (`main.tex:202-204`, `main.tex:288-290`, `arXiv:2202.13727`)**:
   On any connected tree $G$ with $n \ge 2$ vertices, $m = n - 1$, so the literal bound $\frac{1}{2} + \frac{n}{2m} = 1 + \frac{1}{2m} > 1$ strictly exceeds $1$ and cannot be achieved by any cut (since every cut has size at most $\mathrm{mc}(G) = m > 0$). This is proved formally in `Papers.arxiv_2202_13727.no_cut_achieves_thm2_ratio_of_isTree` and concretely on $K_2$ in `Papers.arxiv_2202_13727.counterexample_thm2_thm3_K2`. On trees, both `maxCutThm2` and `maxCutThm3` compute an exact maximum cut (ratio $1$). Accordingly, we formalize both the sharp non-tree statements under $n \le m$ (`theorem_2_approx`, `theorem_3_linear_sparse`) and unified statements with ratio $\min\bigl(1, \frac{1}{2} + \frac{n}{2m}\bigr)$ (`theorem_2_approx_unified`, `theorem_3_linear_sparse_unified`) that hold for all connected graphs with $m \ge 1$ and directly yield Corollaries 1–3 (including trees).

2. **Maximum degree $\Delta = 1$ in Corollary 1 (`main.tex:282-284`, `arXiv:2202.13727`)**:
   For a connected graph with maximum degree $\Delta = 1$ (namely $K_2$), the literal expression $\frac{1}{2} + \frac{1}{\Delta} = \frac{3}{2} > 1$ exceeds $1$, as formally witnessed by `Papers.arxiv_2202_13727.counterexample_cor1_K2`. For all $\Delta \ge 2$, $\frac{1}{2} + \frac{1}{\Delta} \le 1$, and `corollary_1_max_degree` establishes the exact $(\frac{1}{2} + \frac{1}{\Delta})$-approximation bound for all connected graphs with $m \ge 1$ and $\Delta \ge 2$ (including trees), alongside the unified $\min(1, \frac{1}{2} + \frac{1}{\Delta})$ bound for $\Delta \ge 1$ in `corollary_1_max_degree_unified`.
