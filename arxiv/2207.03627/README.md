# Expansion of Random 0/1 Polytopes (`arXiv:2207.03627v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Brett Leroux and Luis Rademacher, *"Expansion of random 0/1 polytopes"*
(`arXiv:2207.03627v1`, `arXiv:2207.03627`), establishing that the edge expansion of a random $0/1$
polytope in $\mathbb{R}^d$ is at least $1 / (12 d)$ with high probability and its vertex expansion
is $\Omega(1 / d^{3/2})$ with high probability under all three random models considered in the
paper (balls-into-bins, binomial, and uniform).

## Source & Attribution

- **Title**: *Expansion of random $0/1$ polytopes*
- **Authors**: Brett Leroux, Luis Rademacher
- **Source**: https://arxiv.org/abs/2207.03627 (`arXiv:2207.03627`; published in *Random Structures & Algorithms*, 2023-08-31, https://doi.org/10.1002/rsa.21184)
- **Copyright**: Copyright © 2022–2023 Brett Leroux and Luis Rademacher.
- **Source Paper License**: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legal code at https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source material and this formalization are provided without warranties (see Section 5 of CC BY 4.0).
- **Modifications**: This directory and `Papers/arxiv_2207_03627.lean` contain an AI-generated Lean 4 formalization (including this `README.md`) adapted from the source preprint.
- **Non-Endorsement**: No endorsement by the original authors is implied.

## Scope

- **Full coverage**: All compiled definitions, conjectures, propositions, lemmas, and theorems in `main.tex` (`arXiv:2207.03627v1`) are formalized unconditionally (inside `namespace Papers.arxiv_2207_03627`) on canonical Euclidean convex polytopes `zeroOnePolytope S ⊆ EuclideanSpace ℝ (Fin d)`, their geometric 1-skeleton graph `Convex.polytopeGraph`, and the standard edge- and vertex-isoperimetric constants `SimpleGraph.edgeIsoperimetric` and `SimpleGraph.vertexIsoperimetric`. This includes a full proof of the vertex expansion result (`thm:vertex`, omitted as "nearly the same" in the preprint) via Harper's vertex-isoperimetric theorem on the binary hypercube.
- **Small-vertex convention**: When a polytope has at most one vertex ($|V(P)| \le 1$), the collection of subsets $S \subset V(P)$ with $1 \le |S| \le |V(P)| / 2$ is empty. The paper's expansion bounds hold vacuously for all such subsets (`HasPolytopeEdgeExpansion` and `HasPolytopeVertexExpansion`), which agree identically with `α ≤ polytopeEdgeExpansion` and `α ≤ polytopeVertexExpansion` whenever $|V(P)| \ge 2$ (also stated directly on `polytopeEdgeExpansion` and `polytopeVertexExpansion` in the non-degenerate regimes for all three models: balls-into-bins at $n \ge 2$, binomial at $p \in (d / 2^d, 1)$, and uniform at $2 \le n \le 2^d$).

## Section-to-Module Mapping

All paper-specific declarations below live in `namespace Papers.arxiv_2207_03627`.

| Paper section / item | Lean module | Main declarations |
|:--- |:--- |:--- |
| §1 (Definition 1, Conjecture 2 `conj:poly`), §3.2 (Definition 4), §4 (Proposition 6 `prop:poly`) | `Papers/arxiv_2207_03627/Polytope.lean` | `unitCube`, `zeroOnePolytope`, `unitCubeGraphIso`, `polytopeEdgeExpansion`, `polytopeVertexExpansion`, `HasPolytopeEdgeExpansion`, `HasPolytopeVertexExpansion`, `MihailVaziraniConjecture`, `WeakMihailVaziraniConjecture`, `incident_edges_not_subset_hyperplane_euclidean` |
| §5.1 (Lemma 7 `lem:proj` and vertex-expansion companion) | `Papers/arxiv_2207_03627/Projection.lean` | `coordProjCLM`, `prefixProjCLM`, `IsZeroOnePolytope.coordProjCLM_image_eq_unitCube_iff`, `IsZeroOnePolytope.hasPolytopeEdgeExpansion_of_coordProj`, `IsZeroOnePolytope.one_div_two_mul_le_polytopeEdgeExpansion_of_coordProj`, `hasPolytopeEdgeExpansion_of_coordProj`, `one_div_two_mul_le_polytopeEdgeExpansion_of_coordProj`, `IsZeroOnePolytope.hasPolytopeVertexExpansion_of_coordProj`, `hasPolytopeVertexExpansion_of_coordProj` |
| §2 (`sec:random` random models) & §5.2 probabilistic tail bounds | `Papers/arxiv_2207_03627/Models.lean` | `ballsIntoBinsMeasure`, `ballsIntoBinsMeasure_eq_pi`, `ballsIntoBinsPolytope`, `binomialCubeMeasure`, `uniformCubeMeasure`, `projDim`, `CoversPrefixCube`, `FiberCardLe`, `ballsIntoBins_proj_bad_le`, `binomialCube_large_p_proj_bad_le`, `uniformCube_proj_bad_le` |
| §1 (Theorem 3 `thm:main`), §3.2 (Theorem 5 `thm:vertex`), §5.2 (Theorems 8–10 `thm:n`, `thm:p`, `thm:uniform`) | `Papers/arxiv_2207_03627/Main.lean` | `ballsIntoBins_edgeExpansion_whp`, `ballsIntoBins_polytopeEdgeExpansion_whp`, `binomialCube_edgeExpansion_whp`, `binomialCube_polytopeEdgeExpansion_whp`, `uniformCube_edgeExpansion_whp`, `uniformCube_polytopeEdgeExpansion_whp`, `randomZeroOnePolytope_edgeExpansion_whp`, `randomZeroOnePolytope_polytopeEdgeExpansion_whp`, `ballsIntoBins_vertexExpansion_whp`, `ballsIntoBins_polytopeVertexExpansion_whp`, `binomialCube_vertexExpansion_whp`, `binomialCube_polytopeVertexExpansion_whp`, `uniformCube_vertexExpansion_whp`, `uniformCube_polytopeVertexExpansion_whp`, `randomZeroOnePolytope_vertexExpansion_whp`, `randomZeroOnePolytope_polytopeVertexExpansion_whp` |
| Top-level export | `Papers/arxiv_2207_03627.lean` | Re-exports all four modules |

## Supporting Reusable Modules

The formalization also builds on three general supporting modules:
- `PaperLib/Analysis/PolyhedralBanach/Skeleton.lean`: polytope 1-skeleton graphs, dual ascent via vertex figures, 1-skeleton connectivity, affine escape / non-coplanarity of incident edges, and edge lifting under continuous linear maps.
- `PaperLib/Combinatorics/SubcubeIsoperimetry/HypercubeExpansion.lean`: exact edge expansion $h_E(Q_k) = 1$ via coordinate-slice induction and the quantitative vertex expansion lower bound $h_V(Q_k) \ge 1 / (4 \sqrt{k})$ from Harper's vertex-isoperimetric theorem (`PaperLib/Combinatorics/HypercubeBandwidth/Compression.lean`).
- `PaperLib/Probability/Combinatorics/SetBernoulli/ConvexEquivalence.lean`: uniform $m$-subset measures (`ProbabilityTheory.uniformSetMeasure`), the binomial mixture identity, Janson–Łuczak–Ruciński binomial-to-uniform comparison for convex subset properties, and balls-into-bins coupon-collector and Chernoff maximum-load bounds.
