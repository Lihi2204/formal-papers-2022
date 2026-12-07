# Graph comparison meets Alexandrov (`arXiv:2212.08016v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **"Graph comparison meets Alexandrov"** by Nina Lebedeva and Anton
Petrunin (`arXiv:2212.08016v2`, published in *Siberian Mathematical Journal* 64 (2023), 624–628).

## Formalization Notes

The notes below record statement discrepancies encountered while formalizing Nina Lebedeva and
Anton Petrunin, *"Graph comparison meets Alexandrov"*, `arXiv:2212.08016v2`
(`https://arxiv.org/abs/2212.08016`; published in *Siberian Mathematical Journal* 64 (2023),
624–628, DOI `10.1134/S0037446623030102`).

### 1. Implicit Adjacency Condition in Vertex Fusion (`Claim`, lines 208–222)

- **Source location**: `graph-alexandrov-en.tex`, lines
  208–222 (`arXiv:2212.08016v2`; corresponding to
  `graph-alexandrov-ru.tex`, lines 171–187).
- **Note**: In the construction of $\Gamma'$ from $\Gamma$ preceding the **Claim**,
  two distinct vertices $v_1$ and $v_2$ are removed from $\Gamma$ and replaced by a vertex $w$
  satisfying:
  1. if $u \sim v_1$ and $u \sim v_2$, then $u \sim w$;
  2. if $u \nsim v_1$ and $u \nsim v_2$, then $u \nsim w$;
  3. in the remaining cases, either $u \sim w$ or $u \nsim w$ may be chosen.

  The text omits the condition that $v_1$ and $v_2$ are adjacent ($v_1 \sim v_2$), although every
  application of vertex fusion in the paper fuses the endpoints of an edge ("applying the vertex
  fusion to the ends of the marked edge(s)", lines 311 and 384, and requiring connectedness of
  $\Gamma$ in the induced-subgraph observation on line 229). In the proof of the **Claim** (line
  217), setting $v_1 = v_2$ in $X$ forces $|\tilde v_1 - \tilde v_2|_{\mathbb{H}} \le
  |v_1 - v_2|_X = 0$ (and hence $\tilde v_1 = \tilde v_2$) when $v_1 \sim v_2$; when
  $v_1 \nsim v_2$, the non-edge inequality $|\tilde v_1 - \tilde v_2|_{\mathbb{H}} \ge 0$ does not
  force $\tilde v_1$ and $\tilde v_2$ to coincide in $\mathbb{H}$.
- **Counterexample on genuine carriers**: Take $\Gamma = P_4$ (`SimpleGraph.pathGraph 5`, the
  connected 5-vertex path $0 - 1 - 2 - 3 - 4$). By the real-line comparison construction, $P_4$
  meets graph comparison in every metric space
  (`Papers.arxiv_2212_08016.meetsComparison_pathGraph`). Fusing the non-adjacent endpoints
  $v_1 = 0$ and $v_2 = 4$ under the unrestricted rules above (choosing $1 \sim w$ and $3 \sim w$ in
  the mixed cases, with $2 \nsim w$ forced) yields the four-cycle $\Gamma' = C_4$
  (`SimpleGraph.cycleGraph 4`), whereas $C_4$-comparison fails in the planar $\ell_\infty$ metric
  space $X = (\mathbb{R} \times \mathbb{R}, \|\cdot\|_\infty)$ at the four points $(0, 1), (1, 0),
  (0, -1), (-1, 0)$. This counterexample is formalized in `Papers/arxiv_2212_08016/Errata.lean` as
  `Papers.arxiv_2212_08016.isUnrestrictedVertexFusion_cycleGraph_four_pathGraph_five`,
  `Papers.arxiv_2212_08016.exists_unrestricted_vertexFusion_counterexample`, and
  `Papers.arxiv_2212_08016.not_forall_meetsComparison_of_isUnrestrictedVertexFusion`.
- **Formalized statement**: Including the edge hypothesis $v_1 \sim v_2$ (`G.Adj v₁ v₂`) in vertex
  fusion (`Papers.arxiv_2212_08016.FusesChain.step` and `Papers.arxiv_2212_08016.VertexFusesTo`
  in `Papers/arxiv_2212_08016/VertexFusion.lean`) makes the **Claim**
  (`Papers.arxiv_2212_08016.MeetsComparison.fuseVertices` in
  `Papers/arxiv_2212_08016/TrivialModel.lean` and
  `Papers.arxiv_2212_08016.meetsComparison_of_adjacent_vertexFusion` in
  `Papers/arxiv_2212_08016/Errata.lean`) and all subsequent results in the paper hold in full
  generality.

## Source & Attribution

- **Title**: Graph comparison meets Alexandrov (Russian companion in source archive:
  *Граф-сравниения и условия Александрова*)
- **Authors**: Nina Lebedeva and Anton Petrunin
- **Copyright / Public-Domain Dedication**: Dedicated to the public domain (`2022`) by the authors
  under the Creative Commons CC0 1.0 Universal (`CC0 1.0`) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2212.08016 (`arXiv:2212.08016v2`, submitted December 15,
  2022); published in *Siberian Mathematical Journal* 64 (2023), 624–628, DOI
  `10.1134/S0037446623030102`.
- **Source Paper License**: Creative Commons CC0 1.0 Universal (`CC0 1.0`) Public Domain
  Dedication (`https://creativecommons.org/publicdomain/zero/1.0/`; full legal text:
  `https://creativecommons.org/publicdomain/zero/1.0/legalcode`).
- **Disclaimer of Warranties**: The source work is provided "as-is", without warranties or
  conditions of any kind, as set out in Section 4(b) of CC0 1.0
  (`https://creativecommons.org/publicdomain/zero/1.0/legalcode`).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2212_08016.lean` and
  `Papers/arxiv_2212_08016/*.lean`) together with `README.md` constitute an
  AI-generated formalization adapted from the source preprint. No endorsement by or affiliation
  with the original authors is implied.

## Mathematical Scope & Foundations

Every definition, claim, observation, lemma, proposition, theorem, corollary, and geometric remark
in `arXiv:2212.08016v2` is formalized unconditionally under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, zero external
megatheorems, and zero unproved conjecture hypotheses. All declarations in `Papers/arxiv_2212_08016/`
are scoped inside `namespace Papers.arxiv_2212_08016`:

- **Hilbert-space $\Gamma$-comparison**: For any simple graph $\Gamma = (V, E)$ (`SimpleGraph V`),
  a metric or pseudometric space $X$ meets $\Gamma$-comparison (`SimpleGraph.MeetsComparison`) when
  every configuration $x \colon V \to X$ admits a model $y \colon V \to \ell^2(\mathbb{N}, \mathbb{R})$
  in the separable real Hilbert space `lp (fun _ : ℕ ↦ ℝ) 2` satisfying
  $d(y(u), y(v)) \le d(x(u), x(v))$ on edges and $d(x(u), x(v)) \le d(y(u), y(v))$ on non-edges.
  For finite graphs, this is proved equivalent to model existence in arbitrary real Hilbert spaces
  and in finite-dimensional Euclidean space $\mathbb{R}^V$.
- **Main dichotomy (`Papers.arxiv_2212_08016.graph_comparison_dichotomy`)**: For every arbitrary
  finite simple graph $\Gamma$ (connected or disconnected, empty or nonempty), either
  $\Gamma$-comparison holds in every metric space, or $\Gamma$-comparison implies
  $C_4$-comparison (`SimpleGraph.cycleGraph 4`), or $\Gamma$-comparison implies $T_3$-comparison
  (`SimpleGraph.starGraph (0 : Fin 4)`).
- **Complete 5-array classification of trivial comparisons
  (`Papers.arxiv_2212_08016.exists_attachedPathCliqueGraph_of_trivial_meetsComparison`,
  `Papers.arxiv_2212_08016.trivial_meetsComparison_iff_exists_attachedPathCliqueGraph`)**: A finite
  connected graph $\Gamma$ has trivial comparison if and only if $\Gamma$ is isomorphic to
  `Papers.arxiv_2212_08016.attachedPathCliqueGraph m₁ k₁ ℓ k₂ m₂` for integers $\ell \ge 0$,
  $m_i \ge k_i \ge 0$ with $m_i > 0 \implies k_i > 0$, constructed from a path $P_\ell$ of length
  $\ell$ and two complete graphs $K_{m_1}, K_{m_2}$ by attaching $k_1$ vertices of $K_{m_1}$ to
  the left endpoint of $P_\ell$ and $k_2$ vertices of $K_{m_2}$ to the right endpoint of $P_\ell$.
  Moreover, $(\mathbb{R}^2, \|\cdot\|_\infty)$ serves as a single universal test space for
  triviality (`Papers.arxiv_2212_08016.trivial_meetsComparison_iff_meetsComparison_real_prod`).
- **Alexandrov curvature & Schoenberg embedding remarks**:
  - On geodesic spaces (`TauCeti.IsGeodesicSpace`), $C_4$-comparison implies nonpositive Alexandrov
    curvature (`TauCeti.IsCATZeroSpace`) and $T_3$-comparison implies nonnegative Alexandrov
    curvature (`TauCeti.IsCBBZeroSpace`); on complete length spaces (`TauCeti.IsLengthSpace`),
    $C_4$-comparison automatically yields Menger convexity and existence of geodesics.
  - Complete bipartite graph comparisons imply $2$-negative type (`Metric.IsPNegativeType 2 X`) and
    isometric embeddability into a real Hilbert space via Schoenberg's criterion
    (`Papers.arxiv_2212_08016.meetsComparison_completeBipartite_hilbert_isometry`).
  - Whenever $C_4 \prec \Gamma$ and $T_3 \prec \Gamma$ (witnessed concretely on the 5-vertex banner
    graph `Papers.arxiv_2212_08016.bannerGraph5`), every complete length space meeting
    $\Gamma$-comparison has vanishing Alexandrov curvature (`IsCATZeroSpace X ∧ IsCBBZeroSpace X`)
    and is isometric to a closed convex subset of a real Hilbert space
    (`Papers.arxiv_2212_08016.exists_closed_convex_hilbert_isometry_of_vertexFusesTo_cycle_and_star`).

One implicit adjacency condition in the definition of vertex fusion (`Claim`, lines 208–222) is
documented with a compiling counterexample on genuine carriers in `## Formalization Notes` and
`Papers/arxiv_2212_08016/Errata.lean`.

## Module Mapping

| Source section (`graph-alexandrov-en.tex`) | Module | Key declarations |
|:--- |:--- |:--- |
| Introduction: $\Gamma$-comparison, component reduction, Alexandrov curvature bounds (lines 153–178, 204–206) | `PaperLib/Topology/MetricSpace/GraphComparison/{Basic,Alexandrov}.lean` | `SimpleGraph.IsComparisonModel`, `SimpleGraph.MeetsComparison`, `SimpleGraph.meetsComparison_iff_forall_connectedComponent`, `SimpleGraph.isCATZeroSpace_of_meetsComparison_cycleGraph_four`, `SimpleGraph.isCBBZeroSpace_of_meetsComparison_starGraph_four` |
| Vertex fusion $\Delta \prec \Gamma$, induced-subgraph observation, cycle/tree/fan reductions (lines 208–231, 277–280, 310–312) | `Papers/arxiv_2212_08016/VertexFusion.lean` | `Papers.arxiv_2212_08016.fuseVertices`, `Papers.arxiv_2212_08016.VertexFusesTo`, `Papers.arxiv_2212_08016.vertexFusesTo_induce_of_connected`, `Papers.arxiv_2212_08016.vertexFusesTo_cycleGraph_four`, `Papers.arxiv_2212_08016.vertexFusesTo_starGraph_of_connected_touching`, `Papers.arxiv_2212_08016.fanGraph5` |
| Multipath definitions, level sequences, 5-array graphs $(m_1, k_1, \ell, k_2, m_2)$ (lines 188–199, 243–255) | `Papers/arxiv_2212_08016/MultipathDefs.lean` | `Papers.arxiv_2212_08016.IsMultipath`, `Papers.arxiv_2212_08016.multipathOfSeq`, `Papers.arxiv_2212_08016.IsMultipathWithSeq`, `Papers.arxiv_2212_08016.IsTrivialMultipathSeq`, `Papers.arxiv_2212_08016.attachedPathCliqueGraph`, `Papers.arxiv_2212_08016.IsValidPathCliqueParams` |
| Shortest-path additivity $(*)$, Multipath **Lemma**, and Sequence **Proposition** (lines 257–390) | `Papers/arxiv_2212_08016/Multipath.lean` | `Papers.arxiv_2212_08016.dist_eq_add_of_ge_two`, `Papers.arxiv_2212_08016.isMultipath_of_not_vertexFusesTo`, `Papers.arxiv_2212_08016.isTrivialMultipathSeq_of_not_vertexFusesTo`, `Papers.arxiv_2212_08016.multipath_level_eq_one_of_four_le`, `Papers.arxiv_2212_08016.multipath_level_eq_one_of_eq_three`, `Papers.arxiv_2212_08016.multipath_level_eq_one_of_eq_two` |
| **Claim**, comparison monotonicity, walk distance $\|v - w\|_\Gamma$, real-line models (lines 217–231, 393–416) | `Papers/arxiv_2212_08016/TrivialModel.lean` | `Papers.arxiv_2212_08016.MeetsComparison.fuseVertices`, `Papers.arxiv_2212_08016.VertexFusesTo.meetsComparison`, `Papers.arxiv_2212_08016.weightedWalkDist`, `Papers.arxiv_2212_08016.meetsComparison_of_isMultipathWithSeq_of_isTrivialMultipathSeq`, `Papers.arxiv_2212_08016.meetsComparison_attachedPathCliqueGraph` |
| **Theorem**, **Corollary**, **Reformulation**, and **Remarks** (lines 179–199, 234–241, 418–437) | `Papers/arxiv_2212_08016/MainTheorem.lean` | `Papers.arxiv_2212_08016.graph_comparison_dichotomy`, `Papers.arxiv_2212_08016.reformulation_connected_trichotomy`, `Papers.arxiv_2212_08016.exists_attachedPathCliqueGraph_of_trivial_meetsComparison`, `Papers.arxiv_2212_08016.trivial_meetsComparison_iff_exists_attachedPathCliqueGraph`, `Papers.arxiv_2212_08016.meetsComparison_completeBipartite_hilbert_isometry`, `Papers.arxiv_2212_08016.exists_closed_convex_hilbert_isometry_of_vertexFusesTo_cycle_and_star` |
| Unrestricted vertex-fusion counterexample & amended Claim (lines 208–222) | `Papers/arxiv_2212_08016/Errata.lean` | `Papers.arxiv_2212_08016.IsUnrestrictedVertexFusion`, `Papers.arxiv_2212_08016.exists_unrestricted_vertexFusion_counterexample`, `Papers.arxiv_2212_08016.not_forall_meetsComparison_of_isUnrestrictedVertexFusion`, `Papers.arxiv_2212_08016.meetsComparison_of_adjacent_vertexFusion` |
| Paper umbrella | `Papers/arxiv_2212_08016.lean` | Re-exports all modules above |
