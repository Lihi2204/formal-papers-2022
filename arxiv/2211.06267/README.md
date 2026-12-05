# Formalization of `arXiv:2211.06267`

## Source & Attribution

- **Title**: *Approximate Max-Flow Min-Multicut Theorem for Graphs of Bounded Treewidth*
- **Author(s)**: Tobias Friedrich, Davis Issac, Nikhil Kumar, Nadym Mallek, Ziena Zeif
- **Copyright**: Copyright © 2022 Tobias Friedrich, Davis Issac, Nikhil Kumar, Nadym Mallek, Ziena Zeif (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.06267v1 (`arXiv:2211.06267v1`, November 2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes the mathematical results of `arXiv:2211.06267v1` under namespace
`Papers.arxiv_2211_06267`:

- **Theorem 2 (`approximate_max_flow_min_multicut`, `approximate_max_flow_min_multicut_explicit`)**:
  On every finite graph $G = (V, E)$ of treewidth at most $r$ with nonnegative edge capacities
  $c : E \to \mathbb{R}_{\ge 0}$ and distinct source–sink pairs $(s_i, t_i)_{i=1}^k$, there exist
  a feasible multicommodity flow $f$ and a feasible multicut $E' \subseteq E$ satisfying
  $$\mathrm{val}(f) \le c(E') \le 272 \ln(r + 1) \cdot \mathrm{val}(f).$$
- **Theorem 6 (`exists_sdd_of_width_le`, `exists_sdd_of_widthDecomposition`)**:
  On every finite graph $G = (V, E)$ of width at most $r$ with nonnegative edge capacities $c$ and
  edge lengths $l$, there exists a small-diameter decomposition $E' \subseteq E$ of total capacity
  at most $136 \ln(r + 1) \sum_{e \in E} c(e) l(e)$.
- **Scope note on computational complexity**: All existence, approximation-ratio, LP duality,
  region-growing, and small-diameter decomposition theorems are proved unconditionally over
  $\mathbb{R}$-valued capacities and lengths. Turing-machine / Word-RAM polynomial-time runtime
  bounds (including cited external algorithms such as Feige–Hajiaghayi–Lee 2005 for approximate
  tree decompositions and Garg–Vazirani–Yannakakis 1996 for solving the multicut LP) are not
  formalized.

## Upstream Carriers Reused

- `PaperLib.Combinatorics.GraphMinor.Treewidth`: canonical `SimpleGraph.IsTreeDecomposition`,
  `SimpleGraph.IsTreeDecompositionOfWidthLe`, `SimpleGraph.HasTreewidthLe`, `SimpleGraph.treewidth`,
  `SimpleGraph.treewidth_eq_zero_iff`, `SimpleGraph.treewidth_completeGraph_fin`, and
  `SimpleGraph.IsMinor` (via `PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor`).
- `CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.Basic`:
  `SimpleGraph.walkLength`, `SimpleGraph.vertexDist`, and
  `SimpleGraph.exists_isPath_walkLength_eq_vertexDist`.
- `CslibFrontier.Foundations.Combinatorics.SimpleGraph.Acyclic`:
  `SimpleGraph.IsTree.pathTo`, `SimpleGraph.IsTree.parent`,
  `SimpleGraph.IsTree.length_pathTo_parent`, and `SimpleGraph.IsTree.adj_iff_parent`.
- `CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming`:
  `Matrix.exists_isGreatest_isLeast_dotProduct_of_nonneg` for unconditional finite LP strong
  duality over $\mathbb{R}$.

## Module Structure

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2211_06267.lean` | Package umbrella re-exporting all submodules |
| `Papers/arxiv_2211_06267/Defs.lean` | Weighted distances, balls, cuts, volumes, flows/multicuts, Conjecture 1, Definition 5 |
| `Papers/arxiv_2211_06267/RegionGrowing.lean` | Lemma 3, Eq. (2), repaired Lemma 4, literal Lemma 4 counterexample |
| `Papers/arxiv_2211_06267/Phase1.lean` | Phase 1 core construction, Lemmas 7–10, literal-attachment counterexample |
| `Papers/arxiv_2211_06267/ShadowBound.lean` | Section 8 shadow bounds (Lemmas 14–19, Claims 20–21), shadow-definition witness |
| `Papers/arxiv_2211_06267/Phase2And3.lean` | Phases 2–3, Lemmas 11–14, Lemma 22, Claim 23, Theorem 6 |
| `Papers/arxiv_2211_06267/FlowCutGap.lean` | LP strong duality, Section 6 treewidth-to-width reduction, Theorem 2, witnesses |

## Statement Correspondence

All 23 compiled environments in the source preprint (`main.tex`) share a single sequential
`[theorem]` counter (`main.tex:26-32`):

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2211_06267.*`) | Module |
| --- | --- | --- |
| Conjecture 1 (`conjecture1`, L216–218) | `kMinorFreeMultiflowMulticutGapConjecture` (`Prop` def) | `Defs.lean` |
| Theorem 2 (`theorem: flow-cut gap`, L220–223) | `approximate_max_flow_min_multicut`, `approximate_max_flow_min_multicut_explicit`, `approximate_max_flow_min_multicut_treewidth` | `FlowCutGap.lean` |
| Section 3 LP Strong Duality (L250–270) | `multiflowValue_le_cutCap`, `multiflowValue_le_edgeVol`, `exists_optimal_multiflow_and_fractional_multicut` | `FlowCutGap.lean` |
| Lemma 3 & Eq. (2) (L299–307) | `region_growing_expectation`, `exists_region_growing_radius` | `RegionGrowing.lean` |
| Lemma 4 (`lemma:sdd_width_0`, L334–355) | `exists_sdd_of_near_set`, `exists_sdd_on_subset_of_near_set` (counterexample: `lemma_sdd_width_0_literal_false`) | `RegionGrowing.lean` |
| Definition 5 (L360–363) | `WidthDecomposition`, `HasWidthLe` | `Defs.lean` |
| Section 6 Reduction (L364–377) | `exists_sdd_of_treewidth_le_add_two`, `exists_sdd_of_treewidth_le` | `FlowCutGap.lean` |
| Theorem 6 (`Theorem: main`, L390–392, L1063–1070) | `exists_sdd_of_width_le`, `exists_sdd_of_widthDecomposition` | `Phase2And3.lean` |
| Lemma 7 (L462–464) | `mem_some_core` | `Phase1.lean` |
| Lemma 8 (L466–468) | `center_subset_bag`, `centerBag_injective` | `Phase1.lean` |
| Lemma 9 (`lemma::coresDisjointRank`, L470–473) | `cores_disjoint_of_same_rank` (counterexample: `literal_phase1_same_rank_overlap_counterexample`) | `Phase1.lean` |
| Lemma 10 (`lem:numberiterations`, L506–513) | `rank_pos_and_le` | `Phase1.lean` |
| Lemma 11 (`lem:nearcentre`, L568–572) | `phase2_near_center` | `Phase2And3.lean` |
| Lemma 12 (L574–581) | `phase2_partition` | `Phase2And3.lean` |
| Lemma 13 (`lem:smalldiameterdecomp`, L597–605) | `phase23_isSmallDiameterDecomp` | `Phase2And3.lean` |
| Lemma 14 (`lem:edgeVolbound`, L664–668, L954–958) | `card_phase2_ball_containing_edge_le`, `card_edge_in_shadow_le` | `Phase2And3.lean`, `ShadowBound.lean` |
| Lemma 15 (`lem:coresinabag`, L715–723) | `card_cores_intersecting_bag_le` | `ShadowBound.lean` |
| Lemma 16 (`lem:noncentervertices`, L726–741) | `vertexRank_lt_of_mem_bag_sdiff_center` | `ShadowBound.lean` |
| Lemma 17 (`lem:corewithhigherrank`, L753–766) | `exists_between_core_of_shadowDomain_inter` | `ShadowBound.lean` |
| Lemma 18 (`lem:shadowGraphInclusion`, L770–790) | `shadowDomain_subset_of_no_lower_between` | `ShadowBound.lean` |
| Lemma 19 (`lem:vertexshadowbound`, L795–798) | `card_strictShadow_cores_le` | `ShadowBound.lean` |
| Claim 20 (`lem:oner_j`, L880–923) | `unique_min_rank_in_descClosed` | `ShadowBound.lean` |
| Claim 21 (`lem:intersectQ_j`, L925–952) | `mem_layer_intersects_center` | `ShadowBound.lean` |
| Lemma 22 (`lemma:phase_2_bound_weight`, L992–1062) | `phase2_cut_weight_le` | `Phase2And3.lean` |
| Claim 23 (`claim: coreset_bound_volume`, L1019–1021) | `phase2_sum_ballVolPrime_le` | `Phase2And3.lean` |

Joint non-degenerate witnesses for the two main theorems are provided in
`Papers.arxiv_2211_06267.theorem2_nontrivial_witness` (on $K_3$ with `treewidth = 2`, positive
multiflow value, and positive multicut capacity) and
`Papers.arxiv_2211_06267.theorem6_nontrivial_witness` (on a 3-vertex width-2 graph with positive
volume and positive decomposition cost).

## Conditional Hypotheses

- **Open conjectures**: Conjecture 1 is stated purely as a `Prop` definition
  (`Papers.arxiv_2211_06267.kMinorFreeMultiflowMulticutGapConjecture`) and is never assumed as an
  axiom.

## Formalization Notes

During formalization of `arXiv:2211.06267v1` (`main.tex`), three local
statement-level issues were identified and resolved while preserving all main theorems
unconditionally:

1. **Constant factor in Lemma 4 (`lemma:sdd_width_0`, `main.tex:334-336`)**:
   The displayed statement prints the upper bound $\frac{1}{8} \ln(r + 1) F$, whereas the paper's
   own proof (`main.tex:353`) and its application in the proof of Theorem 6 (`main.tex:1069`)
   derive and use $8 \ln(r + 1) F$. On a 6-vertex path with unit capacities, edge lengths $1/4$
   except $1/2$ on the middle edge, and $S = \{1, 4\}$ ($r = 2$, $F = 3/2$), every small-diameter
   decomposition has cost at least $1 > \frac{1}{8} \ln(3) \cdot \frac{3}{2}$, as verified by
   `Papers.arxiv_2211_06267.lemma_sdd_width_0_literal_false`. We prove the repaired bound
   $8 \ln(r + 1) F$ in `Papers.arxiv_2211_06267.exists_sdd_of_near_set` (and its subset form
   `exists_sdd_on_subset_of_near_set`), using a single zero-capacity hub vertex on `Option V`
   connected to surviving vertices at their original $G$-distances so intermediate shortest-path
   deletions cannot disconnect surviving vertices from remaining centers.

2. **Phase 1 attachment rule and Lemma 9 (`lemma::coresDisjointRank`, `main.tex:443-473`)**:
   Under the literal attachment rule of `main.tex:443-456` (growing each core inside the subgraph
   induced by `Uncov(V[T'_B]) ∪ A[T'_B]`), distinct uncovered components in Iteration 3 can reach
   the same previously attached vertex, producing overlapping cores of equal rank. This is witnessed
   on a 12-vertex, 6-bag width-3 graph in
   `Papers.arxiv_2211_06267.literal_phase1_same_rank_overlap_counterexample`. We repair Phase 1
   (`Papers.arxiv_2211_06267.phase1Cores`) by defining each core's shadow-domain
   `shadowDomainVerts` to exclude all strict-ancestor cores of rank $\le k$ (not just $< k$) and
   growing each core directly inside its shadow-domain in non-decreasing level order. Because
   Phase 2 processes all cores in top-down level order, every strict-ancestor core (including
   same-rank strict ancestors) is already removed before $R_i$ is processed, preserving Phase 2
   shadow containment (`phase2_ball_subset_shadow`), Lemmas 7–10 (including exact same-rank
   disjointness `cores_disjoint_of_same_rank`), Lemma 18 generalized to `R₂.rank ≤ R₁.rank`
   (`shadowDomain_subset_of_no_lower_between`), and all downstream Section 8–9 bounds.

3. **Shadow definition (`main.tex:684` vs `main.tex:916, 948`)**:
   Line 684 defines the shadow of a core $R$ as the radius-$(b - a)$ ball around $R$ in its
   shadow-domain, whereas the proofs of Claims 20 and 21 (`main.tex:916, 948`) conclude membership
   in the shadow from a path of length at most $b$ from the center of $R$ to $u$. On a 2-vertex
   edge of length $\frac{3}{2} a$ with $b = 2a$, the ball $B(R, b - a)$ is strictly smaller than
   $B(\mathrm{center}(R), b)$, as witnessed by
   `Papers.arxiv_2211_06267.shadow_ball_strict_subset_center_ball`. Defining `shadow` as the
   radius-$b$ ball around `R.center` in `SD_≤(R)` satisfies `B_{SD_≤(R)}(R, b - a) ⊆ shadow(R)`
   by the triangle inequality (`ball_shadowDomain_subset_shadow`), makes the proofs of Claims 20–21
   and Lemma 19 exact, and yields the same $2r^3 + 2r$ bound in Lemma 14 for Phase 2.
