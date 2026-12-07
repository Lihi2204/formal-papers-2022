# Formalization of `arxiv-2203.05588`: *Convex geometries over induced paths with bounded length*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Marisa Gutierrez, Fábio Protti, Silvia B. Tondato
- **Publication**: *Discrete Mathematics* **346** (2023), 113133 (DOI: `10.1016/j.disc.2022.113133`, `arXiv:2203.05588`)
- **Informal source**: `main.tex`
- **Umbrella module**: `Papers.arxiv_2203_05588` (`Papers/arxiv_2203_05588.lean`)

## Source & Attribution

- **Title**: *Convex geometries over induced paths with bounded length*
- **Author(s)**: Marisa Gutierrez, Fábio Protti, Silvia B. Tondato
- **Copyright**: Copyright © 2022 Marisa Gutierrez, Fábio Protti, Silvia B. Tondato (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.05588 (`arXiv:2203.05588v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Layer Architecture

Every definition, lemma, proposition, claim, theorem, and concrete counterexample in `main.tex` is formalized directly on canonical `Mathlib` / `PaperLib` `SimpleGraph V` carriers with zero `sorry`s, zero custom axioms, zero `PaperLib` `megatheorem`s, and zero open-conjecture hypotheses:

1. **Layer 3 (`PaperLib.Combinatorics.GraphConvexity`)**:
   - `PaperLib/Combinatorics/GraphConvexity/Basic.lean`: abstract convexity spaces (`Set.IsConvexityFamily`), hull and extreme-point operators (`Set.convexityHull`, `Set.convexityExt`), Minkowski–Krein–Milman convex geometries (`Set.IsConvexGeometryFamily`), and the Edelman–Jamison anti-exchange theorem (`Set.isConvexGeometryFamily_iff_hasAntiExchange`).
   - `PaperLib/Combinatorics/GraphConvexity/ChordalPaths.lean`: induced (chordless) paths (`SimpleGraph.Walk.IsInducedPath`), chordal off-path interval and length-three bridge theorems (`SimpleGraph.IsChordal.adj_getVert_of_isInducedPath`, `SimpleGraph.IsChordal.bridge_length_three_of_isInducedPath`), and the Dirac–Farber–Jamison simplicial induced-path theorem (`SimpleGraph.IsChordal.exists_isInducedPath_between_isSimplicial`).
   - `PaperLib/Combinatorics/GraphConvexity/Monophonic.lean`: monophonic convexity and the Farber–Jamison theorem (`SimpleGraph.isMonophonicConvexGeometry_iff_isChordal`).

2. **Layer 4 (`Papers/arxiv_2203_05588/`)**:
   - `Defs.lean`: $l^k$-intervals (`SimpleGraph.lkInterval`), $l^k$-convexity (`SimpleGraph.IsLkConvex`, `SimpleGraph.lkConvexity`), iterated steps, capture, and finite stabilization (`SimpleGraph.lkStep`, `SimpleGraph.lkIterStep`, `SimpleGraph.IsLkCaptured`, `SimpleGraph.lkHull`, `SimpleGraph.exists_lkIterStep_eq_lkHull`), simplicial extreme-point characterization and Proposition 1 (`\label{prop:simplicial}`: `SimpleGraph.mem_lkExt_lkHull_isSimplicial`), $l^k$-convex geometries (`SimpleGraph.IsLkConvexGeometry`), $n$-gem graphs (`SimpleGraph.gemGraph`), and solved gems (`SimpleGraph.IsSolvedGem`).
   - `L2Characterization.lean`: general $k \ge 2$ chordality and diameter bounds (`SimpleGraph.isChordal_and_diam_le_of_isLkConvexGeometry`, Section 5 Proposition) and the characterization of $l^2$-convex geometries as chordal $P_4$-free graphs (`SimpleGraph.isLkConvexGeometry_two_iff`, Theorem 1 `\label{thm:l2}`).
   - `L3Characterization.lean`: diameter inheritance on $l^3$-convex subgraphs (`SimpleGraph.IsLkConvex.diam_induce_le_three`, Lemma 1 `\label{lem:diam3}`), Claims 1–3, and the full characterization of $l^3$-convex geometries via chordality, diameter at most `3`, and solved $n$-gems for $n \ge 4$ (`SimpleGraph.isLkConvexGeometry_three_iff` and `SimpleGraph.isLkConvexGeometry_three_iff_dist_le`, Theorem 2 `\label{thm:l3}`).
   - `Examples.lean`: the `7`-vertex chordal $l^3$-convex geometry of Figure 2 (`\label{figure-example}`, `SimpleGraph.figureTwoGraph`) that is not $P_5$-free, the vertex-deletion proof that $l^3$-convex geometries do not form a hereditary graph class (`\label{sec:not-hered}`, `SimpleGraph.exists_connected_isLkConvexGeometry_three_not_hereditary`), and a `9`-vertex connected chordal graph of exact diameter `3` containing a genuine solved `4`-gem (`SimpleGraph.solvedFourGemGraph_joint_witness`).
