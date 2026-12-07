# Formalization: *A Proof of the $(n,k,t)$ Conjectures* (`arXiv:2210.08370v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The items below document a minor omitted hypothesis in Lemma 3.3 and a minor proof-text note in Observation 2.5 of Stacie Baumann and Joseph Briggs, *A Proof of the $(n,k,t)$ Conjectures* (`main.tex`, `arXiv:2210.08370v3`). Neither affects Theorem 3.6 or Theorem 1.4.

### 1. Omitted Hypothesis $t \ge 2$ in Lemma 3.3

- **Source location**: `main.tex`, Section 3, Lemma 3.3 (lines 326–338).
- **Note**: Lemma 3.3 states: *"If $G$ is an $(n,k,t)$-graph, then $\alpha(G) < k-t+2$."* Under the standing assumptions $n \ge k \ge t \ge 1$ introduced in Section 1 (line 150), this inequality fails when $t = 1$ and $k < n$ (the proof on line 333 selects "$t - 2$ vertices in $G - S$", implicitly assuming $t \ge 2$). Specifically, for $n = 2$, $k = 1$, and $t = 1$, the edgeless graph $G = \overline{K_2}$ is a $(2, 1, 1)$-graph with $\alpha(G) = 2 = k - t + 2$, so $\alpha(G) < k - t + 2$ does not hold.
- **Lean counterexample**: `Papers.arxiv_2210_08370.erratum_maxalpha_counterexample` in [`Examples.lean`](Papers/arxiv_2210_08370/Examples.lean) exhibits `⊥ : SimpleGraph (Fin 2)` satisfying `IsNKTGraph G 2 1 1 ∧ ¬ (G.indepNum < 1 - 1 + 2)`.
- **Amended formalization**: `IsNKTGraph.indepNum_lt_of_two_le` (and `IsNKTGraph.card_indepSet_le_of_two_le`, `IsNKTGraph.indepNum_le_of_two_le`) in [`Preliminary.lean`](Papers/arxiv_2210_08370/Preliminary.lean) includes the hypothesis `2 ≤ t`.

### 2. Nonnegative $a_i$ in the Proof of Observation 2.5

- **Source location**: `main.tex`, Section 2, Observation 2.5 (lines 265–286).
- **Note**: Observation 2.5 explicitly assumes $G_1$ and $G_2$ are non-isomorphic ($G_1 \not\cong G_2$), and `ClusterExtremal.lean` formalizes it under `IsEmpty (G₁ ≃g G₂)` (`indepNum_ne_of_isEmpty_iso_of_min_cluster_isNKTGraph`, `IsMinNKTGraph.indepNum_ne_of_isEmpty_iso`, and `nonempty_iso_of_indepNum_eq_of_min_cluster_isNKTGraph`). In the proof of Observation 2.5, `main.tex` line 275 writes *"there exist positive integers $a_1, b_1, a_2, b_2$"*, whereas $a_i = 0$ can occur when $t - 1 \mid k - 1$ (such as $(n,k,t) = (6,5,3)$ with $0K_1 + 2K_3$); the algebraic elimination only requires $a_i \in \mathbb{N}$ and $b_i \ge 1$.

## Source & Attribution

- **Title**: *A Proof of the $(n,k,t)$ Conjectures*
- **Author(s)**: Stacie Baumann, Joseph Briggs
- **Copyright**: Copyright © 2025 Stacie Baumann, Joseph Briggs (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.08370v3 (`arXiv:2210.08370v3`); DOI: https://doi.org/10.37236/12707; The Electronic Journal of Combinatorics (2025-02-14)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all formalizable definitions, observations, lemmas, theorems, corollaries, and concrete examples in `main.tex` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Weak and Strong $(n,k,t)$-Conjectures (Conjecture 1.2, Conjecture 1.3, and Theorem 1.4)**: Every minimum $(n,k,t)$-graph (an $n$-vertex graph in which every $k$-vertex induced subgraph contains a $t$-clique, minimizing the number of edges) is a cluster graph (a disjoint union of cliques), and whenever an $(n,k,t)$-graph exists on a finite vertex type $V$, a minimum $(n,k,t)$-graph on $V$ exists and is a cluster graph.
- **Refined $(n,k,t,r)$ Classification (Theorem 3.6)**: For all $n, k, t, r \in \mathbb{N}$ (covering both the standing regime $1 \le t \le k \le n$ and the parameter-relaxation remark $k > n$ or $t > k$), every minimum $(n,k,t,r)$-graph (an $(n,k,t)$-graph with independence number $\alpha(G) = r$, minimizing the number of edges) is a cluster graph.
- **Section 2 & Section 3 Structural Results**: Basic boundary cases ($t = 1$, $k = t \ge 2$, $n = k$), complemented Turán's theorem (Theorem 2.1), forbidden-subgraph equivalence $\mathrm{Forb}_n(\mathcal{F})$, the Hoffman–Johnson–McDonald classification of minimum cluster $(n,k,t)$-graphs (Theorem 2.2), independence-number uniqueness (Observation 2.5) and component count (Observation 2.4), independent-set deletion (Lemma 3.1), independence-number upper bound (Lemma 3.3, repaired with $2 \le t$), attainability $(r-1)K_1 + K_{n-r+1}$, suboptimal-$\alpha$ non-$(n,k-1,t)$ lemma (Lemma 3.4), and largest $K_t$-free subgraph size (Lemma 3.5).
- **Section 4 Future Directions, Examples & Counterexamples**: Complemented Füredi stability theorem (Theorem 4.3), $(k - t)K_1 + K_{n - k + t}$ $s$-clique count, inclusion-minimal $(n, k, 2)$ construction $(k - 2)K_1 + K_{n - k + 2}$, Example 2.3, sharpness of Lemma 3.4 at $\alpha(H) = a$, Observation 3.7, Section 4 $C_5$ vs. $K_2 + K_3$ and $K_1 + K_4$ saturation comparison, and compiling counterexamples for Lemma 3.3 (`2 ≤ t`) and the necessity of `IsEmpty (G₁ ≃g G₂)` in Observation 2.5. (The open research questions in Section 4—Questions 4.1, 4.2, 4.4, and 4.5, together with the inclusion-minimal maximum-edge conjecture—are unproved future problems and are not claimed.)

All declarations live inside `namespace Papers.arxiv_2210_08370` and are built directly on Mathlib's `SimpleGraph` API (`turanGraph`, `IsCompleteMultipartite`, `CliqueFree`, `IndepSetFree`, `indepNum`, `ConnectedComponent`, `cycleGraph`, `pathGraph`), `TauCeti`'s disjoint graph sum (`⊕g`), canonical cluster graphs (`SimpleGraph.IsClusterGraph` in `PaperLib.NumberTheory.PseudoCographsPolar.PolarGraph`), independence-number invariance/additivity (`PaperLib.Combinatorics.SimpleGraph.Kneser`), and Turán edge-deletion stability (`PaperLib.Combinatorics.ExtremalGraphTheory.TuranStability`).

## Section-to-Module Mapping

| Source Location (`main.tex`) | Mathematical Content | Lean Module & Key Declarations |
| --- | --- | --- |
| Section 1 (lines 70–181) | Cluster graphs, $(n,k,t)$-graphs, minimum $(n,k,t)$-graphs, Conjecture 1.2, Conjecture 1.3, Theorem 1.4 | [`Basic.lean`](Papers/arxiv_2210_08370/Basic.lean) (`IsNKTGraph`, `IsMinNKTGraph`), [`MainTheorem.lean`](Papers/arxiv_2210_08370/MainTheorem.lean) (`isClusterGraph_of_isMinNKTGraph`, `exists_isMinNKTGraph_and_isClusterGraph`, `exists_isMinNKTGraph_and_isClusterGraph_of_le`) |
| Section 2 (lines 183–211) | Boundary cases ($t=1$, $k=t$, $n=k$), Turán's theorem (Theorem 2.1), $\mathrm{Forb}_n(\mathcal{F})$ | [`PreviousResults.lean`](Papers/arxiv_2210_08370/PreviousResults.lean) (`isMinNKTGraph_one_iff`, `isMinNKTGraph_self_iff`, `isMinNKTGraph_card_iff`, `isMinEdge_indepSetFree_iff_iso_compl_turanGraph`, `isMinNKTGraph_two_iff_iso_compl_turanGraph`, `isNKTGraph_iff_forall_copy_compl_free`) |
| Section 2 (lines 223–286) | Theorem 2.2, Example 2.3, Observation 2.4, Observation 2.5 | [`ClusterDecomposition.lean`](Papers/arxiv_2210_08370/ClusterDecomposition.lean) (`indepNum_eq_natCard_connectedComponent`), [`ClusterExtremal.lean`](Papers/arxiv_2210_08370/ClusterExtremal.lean) (`exists_iso_bot_sum_compl_turanGraph_of_min_cluster_isNKTGraph`, `indepNum_ne_of_isEmpty_iso_of_min_cluster_isNKTGraph`), [`Examples.lean`](Papers/arxiv_2210_08370/Examples.lean) (`example2_3_*`, `exists_nonunique_isMinNKTGraph`, `erratum_uniqueindnum_counterexample`) |
| Section 3 (lines 294–386) | Lemma 3.1, Definition 3.2 ($(n,k,t,r)$-graphs), Lemma 3.3, attainability, Lemma 3.4, $K_4 + K_4$ sharpness | [`Basic.lean`](Papers/arxiv_2210_08370/Basic.lean) (`IsNKTRGraph`, `IsMinNKTRGraph`, `IsMinNKTLeIndepGraph`), [`Preliminary.lean`](Papers/arxiv_2210_08370/Preliminary.lean) (`IsNKTGraph.induce_compl_indepSet`, `IsNKTGraph.indepNum_lt_of_two_le`, `isNKTRGraph_bot_sum_top`, `not_isNKTGraph_pred_of_isMinNKTLeIndepGraph`), [`Examples.lean`](Papers/arxiv_2210_08370/Examples.lean) (`sharpness3_4_*`, `erratum_maxalpha_counterexample`) |
| Section 3 (lines 390–404) | Lemma 3.5: largest $K_t$-free subgraph of a cluster graph | [`ClusterDecomposition.lean`](Papers/arxiv_2210_08370/ClusterDecomposition.lean) (`clusterSmallVertCount`, `clusterLargeCompCount`, `isNKTGraph_iff_largeCompCount_mul_add_smallVertCount_le`, `largeCompCount_mul_add_smallVertCount_eq_of_not_isNKTGraph_pred`) |
| Section 3 (lines 408–738) | Figure 1 center-extension, Theorem 3.6, parameter relaxation, Observation 3.7 | [`CenterExtension.lean`](Papers/arxiv_2210_08370/CenterExtension.lean) (`addCentersGraph`, `isNKTGraph_addCentersGraph`), [`MainTheorem.lean`](Papers/arxiv_2210_08370/MainTheorem.lean) (`isClusterGraph_of_isMinNKTRGraph`, `indepNum_ne_of_isMinNKTGraph_of_isEmpty_iso`), [`Examples.lean`](Papers/arxiv_2210_08370/Examples.lean) (`obs3_7_*`, `exists_nonunique_isMinNKTRGraph`) |
| Section 4 (lines 740–812) | Complemented Füredi stability (Theorem 4.3), extremal constructions, $C_5$ vs. $K_2+K_3$ and $K_1+K_4$ saturation comparison | [`FutureDirections.lean`](Papers/arxiv_2210_08370/FutureDirections.lean) (`furedi_edgeAdd_cluster`, `isNKTGraph_bot_sum_top_of_sub`, `card_cliqueFinset_bot_sum_top`, `isInclusionMinimalNKTGraph_bot_sum_top_two`), [`Examples.lean`](Papers/arxiv_2210_08370/Examples.lean) (`sec4_cycle5_isInclusionMinimalNKTGraph`, `sec4_cycle5_not_isClusterGraph`, `sec4_k2_add_k3_*`, `sec4_k1_add_k4_*`, `sec4_cycle5_lt_cluster_edges`) |
| Root export | Umbrella module re-exporting all 9 submodules | [`../arxiv-2210.08370.lean`](Papers/arxiv_2210_08370/) |
