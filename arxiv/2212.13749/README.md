# Formalization of `arXiv:2212.13749v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of A. I. Bolotnikov, *"On a matching arrangement of a graph and LP-orientations of a matching polyhedron"* (`arXiv:2212.13749v1`), proving every compiled definition, theorem, and enumerative corollary under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On a matching arrangement of a graph and LP-orientations of a matching polyhedron*
- **Author(s)**: Aleksey Bolotnikov
- **Copyright**: Copyright © 2022 Aleksey Bolotnikov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.13749 (`arXiv:2212.13749v1`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Pinned source version**: `arXiv:2212.13749v1` (`main.tex`).
- **Formalization notes**: None (see `## Formalization Notes`).

## Module Map

### Paper-Specific Modules (`namespace Papers.arxiv_2212_13749`)

- `Papers/arxiv-2212.13749.lean`: Umbrella re-export module.
- `Papers/arxiv-2212.13749/Defs.lean`: Definitions 1–6 (central hyperplane arrangements, matching hyperplanes, matching arrangements `MA(G)` and `MA(G, N)`, matching polyhedron `P(G)` in `Fin n → ℝ`), coordinate linear functionals `f_α`, LP-orientations `L(P)`, and the region map `F(O)`.
- `Papers/arxiv-2212.13749/MainResult.lean`: Centrality of `MA(G)`, Theorem 1 (Edmonds' vertex theorem), the Main Theorem (`F(O)` is a region of `MA(G)` and `F : L(P(G)) → RG(MA(G))` is a bijection), and the Zaslavsky characteristic-polynomial cardinality formula in the intrinsic space `G.edgeSet → ℝ`.
- `Papers/arxiv-2212.13749/Enumerated.lean`: Transport of centrality, Theorem 1, the Main Theorem, and the characteristic-polynomial formula to `Fin n → ℝ` via an edge enumeration `N : G.edgeSet ≃ Fin n`, together with concrete non-vacuity witnesses on `K₂` (`|L(P(K₂))| = 2`) and `K₃`.

### Supporting Reusable `PaperLib` Modules

- `PaperLib/Optimization/Combinatorial/MatchingPolytopeContraction.lean`: Odd-set contraction and inductive LP-support machinery for multigraph matching polytopes.
- `PaperLib/Optimization/Combinatorial/MatchingPolytope.lean`: Edmonds' matching polytope theorem (`SimpleGraph.matchingPolytope`, `SimpleGraph.matchingPolytope_eq_convexHull`, `SimpleGraph.extremePoints_matchingPolytope`).
- `PaperLib/Optimization/Combinatorial/MatchingPolytopeAdjacency.lean`: Simple edge paths, simple even edge cycles, and the Chvátal–Schrijver vertex-adjacency characterization (`SimpleGraph.isAdjacentVertex_matchingPolytope_iff`, `SimpleGraph.isAdjacentVertex_matchingPolytope_iff_exists`).

## Paper-to-Lean Correspondence

| Source Claim (`main.tex`) | Lean Declaration (`Papers.arxiv_2212_13749.*`) |
| --- | --- |
| Def. 1 (`main.tex:44-46`, hyperplane arrangement) | `Finset (HyperplaneArrangement.AffineHyperplane ℝ V)` |
| Def. 2 (`main.tex:47`, central arrangement) | `IsCentralArrangement`, `matchingArrangement_central`, `matchingArrangementEnum_central` |
| Def. 3 (`main.tex:49-52`, region of an arrangement) | `HyperplaneArrangement.IsRegion`, `HyperplaneArrangement.Region` |
| Def. 4 (`main.tex:54-57`, simple path / even cycle) | `SimpleGraph.IsSimpleEdgePath`, `SimpleGraph.IsSimpleEvenEdgeCycle` |
| Def. 5 (`main.tex:58-60`, matching arrangement `MA(G, N)`) | `alternatingHyperplane`, `matchingArrangement`, `matchingArrangementEnum` |
| Def. 6 (`main.tex:61-67`, matching polyhedron `P(G)`) | `SimpleGraph.matchingPolytope`, `matchingPolytopeEnum`, `mem_matchingPolytopeEnum_iff` |
| Theorem 1 (`main.tex:68-72`, Edmonds' vertex theorem) | `edmonds_vertex_theorem`, `matchingIndicatorEnum_equiv`, `edmonds_vertex_theorem_enum` |
| LP-orientations & map `F` (`main.tex:74-82`) | `IsAdmissibleLinearFunctional`, `inducedOrientation`, `IsLPOrientation`, `LPOrientation`, `lpOrientationRegionMap`, `lpOrientationRegionMapEnum` |
| Main Theorem, Part 1 (`main.tex:88`, `F(O) ∈ RG(MA(G))`) | `lpOrientationRegionMap_isRegion`, `lpOrientationRegionMapEnum_isRegion` |
| Main Theorem, Part 2 (`main.tex:89`, `F` is a bijection) | `lpOrientationToRegion_bijective`, `lpOrientationRegionEquiv`, `lpOrientationToRegionEnum_bijective`, `lpOrientationRegionEquivEnum` |
| Intro cardinality formula (`main.tex:40`, Zaslavsky) | `natCard_lpOrientation_eq_regionCount`, `natCard_lpOrientation_eq_neg_one_pow_mul_charPoly_eval_neg_one`, `natCard_lpOrientationEnum_eq_regionCount`, `natCard_lpOrientationEnum_eq_neg_one_pow_mul_charPoly_eval_neg_one` |
