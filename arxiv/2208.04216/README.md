# Exact Learning of Multitrees and Almost-Trees Using Path Queries

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 (`v4.36.0`) formalization of Ramtin Afshar and Michael T. Goodrich,
*"Exact Learning of Multitrees and Almost-Trees Using Path Queries"* (`arXiv:2208.04216`),
verified unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`s, zero external megatheorems, and zero open-conjecture axioms.

## Source & Attribution

- **Title**: *Exact Learning of Multitrees and Almost-Trees Using Path Queries*
- **Author(s)**: Ramtin Afshar, Michael T. Goodrich
- **Copyright**: Copyright © 2022 Ramtin Afshar, Michael T. Goodrich (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.04216 (`arXiv:2208.04216v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live inside `namespace Papers.arxiv_2208_04216` and are exported via the root
module [`Papers/arxiv_2208_04216.lean`](Papers/arxiv_2208_04216/). The formalization builds on
`Mathlib`, `Cslib` (`Cslib.Algorithms.Lean.Query.FreeM`, `Cslib.Foundations.Relation.Defs`,
`Cslib.Probability.PMF`), and `CslibFrontier` (`Digraph.Connectivity`, `Digraph.Arborescence`,
`Relation.Acyclic`, `ExpBounds`, `Probability.Concentration`, `Probability.Product`, and
`Probability.PMF.{Event,Union,Uniform,BindFailure}`).

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | Core graph definitions (`IsDAG`, `IsRootedDAG`, `IsArborescence`, `IsMultitree`, `IsAlmostTree`, `IsTransitiveEdge`, `HasNoTransitiveEdge`, `IsEvenSeparator`, `IsRepairedEvenSeparator`, `IsNearSeparator`, `HasBoundedPathsFromRoot`), sequential query monads (`PathQuery`, `SepQuery` over `Cslib.FreeM`), and synchronous parallel query model (`ParQueryAlg`, `RandParAlg`). |
| `BasicGraph.lean` | Structural lemmas on DAGs, dipaths, transitive-reduction covers, arborescences, multitree reverse/descendant arborescences, separator splits, and almost-tree decompositions (`IsAlmostTree.isRootedDAG`, `IsAlmostTree.hasBoundedPathsFromRoot_two`, `IsAlmostTree.unique_crossEdge_of_arborescence`). |
| `DirectedTrees.lean` | Sequential root finding (`findRootProg`), Algorithm 1 (`learnShortTreeProg`, `learn_short_directed_tree`), undirected-to-directed orientation (`orientTree`), Algorithm 8 (`learnUndirectedTreeOfDirected`), and short-height undirected tree learning (`learn_undirected_tree_short`). |
| `HeavySkeleton.lean` | Binary search along ancestor chains and induced Hasse skeleton maintenance (`SkelHasseInv`) for arbitrary-height trees. |
| `ArbitraryHeightTrees.lean` | Theorem `thm:arbitrary` (`learn_arbitrary_directed_tree`, $O(n^{3/2}\sqrt{\log n})$ path queries) and full Theorem `thm:alg_reduction` (`thm_alg_reduction`, separator queries on undirected trees). |
| `ProbTools.lean` | Uniform sampling on `Finset` (`sampleFinset`), Lemma `lem:elements_scattered` (`lemma_elements_scattered`), Hoeffding estimates Equations (1)–(2) (`eq1a_hoeffding`–`eq2b_hoeffding`), and adaptive Bernoulli concentration (`adaptive_bernoulli_tail_le`). |
| `ParallelPrimitives.lean` | Path covers from bounded root-path counts, scattering shrinkage bounds, and 1-round parallel query primitives (`queryAncestorsIn`, `queryDescendantsIn`, `queryMinimalIn`, `queryMaximalIn`). |
| `RootAndParent.lean` | Algorithm 2 (`learnRootAlg`, `lemma_root_complexity`) and Algorithm 7 (`learnParentAlg`, `lemma_parent_complexity`). |
| `SeparatorExistence.lean` | Theorem `theorem:has-separator` counterexample family (`starPathTree`, `not_exists_evenSeparator_starPathTree`, `counterexample_has_separator_k12`), repaired separator existence (`exists_repairedEvenSeparator`, `exists_evenSeparator_of_mod_ne_one`), Lemma `lem:exist-separator` (`lemma_exist_separator_repaired`), Algorithm 3 (`filterSeparatorAlg`), and Lemma `lem:filter-separator` (`lemma_filter_separator`). |
| `LearnSeparator.lean` | Algorithm 4 (`learnSeparatorAlg`), Lemma `lem:learn-separator` (`lemma_learn_separator`), and Lemma `lem:learn-separator-complexity` (`lemma_learn_separator_complexity`). |
| `SpanningTreeStep.lean` | Subtype path-faithfulness, base-case brute-force arborescence learning, and single-step synchronous divide-and-conquer invariants for Algorithm 5. |
| `SpanningTree.lean` | Algorithm 5 (`learnSpanningTreeAlg`) and Theorem `thm:DAG-complexity` (`thm_DAG_complexity`). |
| `AlmostTreeUpper.lean` | Algorithm 6 (`learnCrossEdgeAlg`), Lemma `lem:learn-cross-edge` (`lemma_learn_cross_edge`), and the Almost-Tree Learning Theorem (`thm_almost_tree_learning`). |
| `ButterflyNetwork.lean` | Definition `def:butterfly` (`ButterflyVertex`, `butterflyDigraph`, `IsButterflyNetwork`), multitree/degree/height proofs, root/leaf counts, and recursive composition (`butterflyDigraph_recursive_decomp`). |
| `Multitrees.lean` | Reverse parallel query simulation (`reverseParAlg`), arborescence lifting, and Theorem `thm:multitree` (`thm_multitree`). |
| `ButterflyLearning.lean` | Subtype and reverse `Cslib.FreeM` lifting, 10-step randomized butterfly learner (`learnButterflyAlg`), and the Butterfly Network Learning Theorem (`thm_butterfly_learning`). |
| `QueryLowerBounds.lean` | Kraft inequality (`kraft_freeM`), Yao minimax lower bounds for randomized Monte Carlo learners (`yao_quad_mc`, `yao_kraft_mc`), and degree-2 cross-edge sharpness (`degree_two_almostTree_crossEdge_leaves`). |
| `AlmostTreeLower.lean` | Explicit degree-3 height-$h$ almost-tree families (`almostTreeInst`), the Almost-Tree Lower Bound Theorem (`thm_almost_tree_lower_bound`), and four joint non-vacuity witnesses. |

## Formalization Notes

1. **Even-separator existence (`theorem:has-separator`, `main.tex:670-676`, and `lem:exist-separator`, `main.tex:680-687`, `arXiv:2208.04216`)**:
   - In Definition `def:even-separator` (`main.tex:319-323`), a vertex $v$ is called an even-separator if $|V|/d \le \mathrm{count}(v, V) \le |V|(d-1)/d$ (`IsEvenSeparator`). When $|V| \equiv 1 \pmod d$, however, the rooted star of $d$ disjoint paths of equal length $k \ge 1$ attached to the root (`starPathTree d k`, having $|V| = dk + 1$ vertices and maximum degree $d$) admits no vertex satisfying the unweakened lower bound: the root has $|V| > |V|(d-1)/d$ descendants, while every non-root vertex has at most $k = (|V|-1)/d < |V|/d$ descendants.
   - We prove this counterexample unconditionally under standard Lean axioms for the entire family $d \ge 2, k \ge 1$ (`not_exists_evenSeparator_starPathTree`) as well as the minimal 3-vertex tree $K_{1,2}$ at $d = 2, k = 1$ (`counterexample_has_separator_k12`).
   - **Sharp repair**: adjusting the lower bound by one vertex to $(|V|-1)/d \le \mathrm{count}(v, V) \le |V|(d-1)/d$ (`IsRepairedEvenSeparator`) holds for every degree-$d$ rooted DAG with $d \ge 2$ and $|V| \ge 2$ (`exists_repairedEvenSeparator`), implies `IsNearSeparator` for $|V| \ge 2(d+1)$ (`IsRepairedEvenSeparator.toNear`), and yields `lemma_exist_separator_repaired` with probability at least $(|V|-1)/(d|V|)$. Moreover, whenever $|V| \bmod d \ne 1$, the original unweakened bound holds unconditionally (`exists_evenSeparator_of_mod_ne_one`, `lemma_exist_separator_of_mod_ne_one`). All downstream theorems (`lemma_filter_separator`, `lemma_learn_separator`, `thm_DAG_complexity`, `thm_almost_tree_learning`, `thm_multitree`) are proved in full using `IsRepairedEvenSeparator`.

2. **Degree sharpness and asymptotic regime in the almost-tree lower bound (`main.tex:915-921`, `arXiv:2208.04216`)**:
   - The lower bound theorem (`thm_almost_tree_lower_bound`) is proved for all maximum degree bounds $d \ge 3$, vertex counts $n \ge 64$, and heights $\lceil \log_2 n \rceil + 2 \le h \le n / 4$, for both randomized algorithms (Monte Carlo with success probability $\ge 3/4$, hence also Las Vegas) in expected query complexity (`expectedQueriesENN`) and deterministic worst-case algorithms, with explicit constant $c = 1/8192$.
   - The degree requirement $d \ge 3$ is sharp for the $\Omega(n h)$ term: `degree_two_almostTree_crossEdge_leaves` proves unconditionally that in any degree-2 almost-tree $G = T \sqcup \{(s, t)\}$, both $s$ and $t$ must be leaves of the spanning arborescence $T$, and $T$ has at most $2$ leaves; thus once $T$ is known, at most $2$ path queries identify the cross-edge.

3. **Filter-separator selection (`alg:filter-separator`, `main.tex:722-757`) and spanning-tree threshold (`main.tex:702` vs. `main.tex:1043`)**:
   - In `alg:filter-separator`, the partial order obtained from $S \times S$ path queries does not reveal an explicit decomposition of $A(v)$ into paths $P_1, \dots, P_c$. Our formalization `filterSeparatorAlg` selects the minimal low-estimate vertices and maximal high-estimate vertices in the induced poset on $S$ (each an antichain of cardinality at most $c$), preserving the exact $O(c|V|)$ query bound, $O(1)$ round bound, and the size and separator-retention guarantees of `lemma_filter_separator`.
   - In Section 4.1 (`main.tex:702`), the informal prose writes the even-separator interval for verifying $w$, whereas the detailed pseudocode in Appendix C (`alg:spanning-tree`, `main.tex:1043`) uses the near-separator interval $|V|/(d+2) \le |V_1| \le |V|(d+1)/(d+2)$ matching `lem:learn-separator`; our formalization follows `main.tex:1043`.
   - Following Section 2 (`main.tex:296`), graphs learned from path queries are assumed to contain no transitive edges (`HasNoTransitiveEdge G`), which is included in `IsAlmostTree` and holds automatically for all arborescences and multitrees (`IsMultitree.noTransitive`).

## Theorem and Definition Correspondence

Every compiled definition, algorithm, lemma, equation, and theorem in `main.tex` is mapped below (LaTeX `\begin{comment}...\end{comment}` blocks are excluded from compilation).

| Source Item (`main.tex`) | Lean Declaration(s) in `Papers.arxiv_2208_04216` | Status |
| :--- | :--- | :--- |
| Rooted DAG (`main.tex:240-243`) | `IsDAG`, `IsRoot`, `IsRootedDAG` (`Defs.lean`) | Faithful |
| Arborescence (`main.tex:246-248`) | `IsArborescence` (`Defs.lean`) | Faithful |
| Multitree (`main.tex:252-254`) | `IsMultitree`, `IsMultitree.induced_descendants_isArborescence` (`Defs.lean`, `BasicGraph.lean`) | Faithful |
| Butterfly network `def:butterfly` (`main.tex:259-265`) | `ButterflyVertex`, `butterflyDigraph`, `IsButterflyNetwork`, `butterflyDigraph_recursive_decomp` (`ButterflyNetwork.lean`) | Faithful |
| Ancestry `A(v), D(v), C(v)` (`main.tex:278-280`) | `parents`, `children`, `ancestors`, `descendants` (`Defs.lean`) | Faithful |
| Path query & `count(s, X)` (`main.tex:283-285`) | `pathQuery`, `pathCount`, `PathQuery`, `pathOracle` (`Defs.lean`) | Faithful |
| Transitive edge (`main.tex:298-300`) | `IsTransitiveEdge`, `HasNoTransitiveEdge` (`Defs.lean`) | Faithful |
| Almost-tree `def:almost-tree` (`main.tex:305-308`) | `IsAlmostTree`, `HeightLe`, `HasHeight` (`Defs.lean`) | Faithful |
| Even-separator `def:even-separator` (`main.tex:319-323`) | `IsEvenSeparator`, `IsRepairedEvenSeparator` (`Defs.lean`) | Faithful + repaired companion |
| Algorithm 1 `alg:learn-short-tree` (`main.tex:387-429`) | `learnShortTreeFromRoot`, `learnShortTreeProg` (`DirectedTrees.lean`) | Faithful |
| Short directed tree theorem (`main.tex:439-441`) | `learn_short_directed_tree` (`DirectedTrees.lean`) | Faithful |
| Theorem `thm:arbitrary` (`main.tex:448-450`, `940-947`) | `learnArbitraryTreeProg`, `learn_arbitrary_directed_tree` (`ArbitraryHeightTrees.lean`) | Faithful |
| Separator query & Algorithm 8 `alg:alg_reduction` (`main.tex:959-998`) | `sepQuery`, `SepQuery`, `sepOracle`, `learnUndirectedTreeOfDirected` (`Defs.lean`, `DirectedTrees.lean`) | Faithful |
| Theorem `thm:alg_reduction` (`main.tex:459-461`, `1008-1014`) | `learn_undirected_tree_short`, `learn_undirected_tree_arbitrary`, `thm_alg_reduction` (`DirectedTrees.lean`, `ArbitraryHeightTrees.lean`) | Faithful |
| Algorithm 2 `alg:learn-root` (`main.tex:493-536`) | `learnRootAlg`, `learnRootByEps` (`RootAndParent.lean`) | Faithful |
| Lemma `lem:elements_scattered` (`main.tex:541-553`) | `lemma_elements_scattered` (`ProbTools.lean`) | Faithful |
| Lemma `lem:root_complexity` (`main.tex:556-582`) | `learnRootAlg_spec`, `lemma_root_complexity` (`RootAndParent.lean`) | Faithful |
| Multitree algorithm & Theorem `thm:multitree` (`main.tex:588-605`) | `learnMultitreeAlg`, `thm_multitree` (`Multitrees.lean`) | Faithful |
| Butterfly algorithm & Theorem (`main.tex:618-659`) | `learnButterflyAlg`, `thm_butterfly_learning` (`ButterflyLearning.lean`) | Faithful |
| Theorem `theorem:has-separator` (`main.tex:670-676`) | `not_exists_evenSeparator_starPathTree`, `counterexample_has_separator_k12`, `exists_repairedEvenSeparator`, `exists_evenSeparator_of_mod_ne_one` (`SeparatorExistence.lean`) | Repaired (see Formalization Notes) |
| Lemma `lem:exist-separator` (`main.tex:680-687`) | `lemma_exist_separator_of_exists`, `lemma_exist_separator_repaired`, `lemma_exist_separator_of_mod_ne_one` (`SeparatorExistence.lean`) | Repaired (see Formalization Notes) |
| Near-separator `def:near-separator` (`main.tex:692-697`) | `IsNearSeparator`, `IsEvenSeparator.toNear`, `IsRepairedEvenSeparator.toNear` (`Defs.lean`) | Faithful |
| Algorithm 3 `alg:filter-separator` (`main.tex:722-757`) | `filterSeparatorAlg` (`SeparatorExistence.lean`) | Faithful (see Formalization Notes) |
| Equations (1)–(2) (`main.tex:1211-1225`) | `eq1a_hoeffding`, `eq1b_hoeffding`, `eq2a_hoeffding`, `eq2b_hoeffding` (`ProbTools.lean`) | Faithful |
| Lemma `lem:filter-separator` (`main.tex:762-768`, `1198-1231`) | `eval_filterSeparatorAlg_spec`, `filterSeparator_card_le`, `lemma_filter_separator` (`SeparatorExistence.lean`) | Faithful |
| Algorithm 4 `alg:learn-separator` (`main.tex:1063-1123`) | `learnSeparatorAlg` (`LearnSeparator.lean`) | Faithful |
| Lemma `lem:learn-separator` (`main.tex:774-781`, `1235-1265`) | `learnSeparator_spec`, `lemma_learn_separator` (`LearnSeparator.lean`) | Faithful |
| Lemma `lem:learn-separator-complexity` (`main.tex:783-797`) | `lemma_learn_separator_complexity` (`LearnSeparator.lean`) | Faithful |
| Algorithm 7 `alg:learn-parent` & Lemma `lem:parent_complexity` (`main.tex:1128-1191`) | `learnParentAlg`, `learnParentByEps`, `lemma_parent_complexity` (`RootAndParent.lean`) | Faithful |
| Algorithm 5 `alg:spanning-tree` & Theorem `thm:DAG-complexity` (`main.tex:799-805`, `1022-1059`, `1268-1284`) | `learnSpanningTreeAlg`, `learnSpanningTree_spec`, `thm_DAG_complexity` (`SpanningTreeStep.lean`, `SpanningTree.lean`) | Faithful |
| Algorithm 6 `alg:learn-cross-edge` & Lemma `lem:learn-cross-edge` (`main.tex:835-883`) | `learnCrossEdgeAlg`, `lemma_learn_cross_edge` (`AlmostTreeUpper.lean`) | Faithful |
| Almost-tree learning theorem (`main.tex:886-892`) | `learnAlmostTreeAlg`, `thm_almost_tree_learning` (`AlmostTreeUpper.lean`) | Faithful |
| Almost-tree lower bound theorem (`main.tex:915-921`) | `almostTreeInst`, `thm_almost_tree_lower_bound`, `degree_two_almostTree_crossEdge_leaves` (`QueryLowerBounds.lean`, `AlmostTreeLower.lean`) | Faithful (sharp `d ≥ 3`; see Formalization Notes) |

## Joint Non-Vacuity Witnesses

Four concrete, non-degenerate instances in `AlmostTreeLower.lean` verify that the hypotheses of all
headline theorems are jointly inhabited on intended-domain graphs:

- `nonvacuity_almostTree`: 64-vertex, degree-3, exact height-8 almost-tree (`Fin 64`).
- `nonvacuity_butterfly_multitree`: 12-vertex, 4-root, degree-4, exact height-2 butterfly network (`ButterflyVertex 2`).
- `nonvacuity_rootedDAG`: 64-vertex, degree-3 rooted DAG with at most 2 directed paths from the root to every vertex.
- `nonvacuity_arborescence`: 64-vertex, degree-3, height-$\le 8$ spanning arborescence.
