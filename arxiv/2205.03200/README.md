# K-Color Region Select Game (`arXiv:2205.03200v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Ahmet Batal and Neslihan Gügümcü, *K-color region select game*, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematically substantive discrepancies identified during the formalization of Ahmet Batal and Neslihan Gügümcü, *K-color region select game* (`region_select2.tex`, `arXiv:2205.03200v1`).

### 1. Zero-crossing unknot boundary case in Corollary 4.5

- **Source location**: `region_select2.tex`, Section 4.1, lines 648–650 (`Corollary`, following Proposition 4.4 at lines 620–623) in `arXiv:2205.03200v1`.
- **Published statement**: "Take a checkerboard shading of a knot diagram $D$. Then, the unshaded regions are alternating if and only if all shaded regions are incident to even number of edges, and vice versa."
- **Note**: In Section 1 (`region_select2.tex`, lines 118–121), the paper explicitly defines a crossingless component as a *loop* with one edge and zero vertices and states that any knot diagram with $n \ge 0$ vertices divides $S^2$ into $n + 2$ regions. While Proposition 4.4 explicitly excludes simple-loop boundary components ("each connected component of the boundary of each shaded region, except the simple loop ones, have all even number of edges"), Corollary 4.5 omits this exclusion when specializing to knot diagrams.
- **Counterexample**: For $n = 0$, the crossingless unknot diagram (`PlanarLinkDiagram.ofLoops 1`, which satisfies `IsKnotDiagram`) divides $S^2$ into one unshaded region and one shaded region separated by a single loop edge. Since the diagram has no vertices, any signing of the unshaded region is vacuously alternating, whereas the single shaded region is incident to $1$ edge (which is odd). Symmetrically, flipping the shading yields a vacuously alternating shaded subset while the single unshaded region has $1$ incident edge.
- **Formalized counterexample & adjusted formulation (`Papers/arxiv_2205_03200/AlternatingSign.lean`)**:
  - Counterexample: `Papers.arxiv_2205_03200.exists_counterexample_cor4_5_zero` (compiled and verified under standard Lean axioms).
  - Amended statements (requiring `1 ≤ n` crossings):
    - `Papers.arxiv_2205_03200.PlanarLinkDiagram.isAlternatingShadingSubset_false_iff_of_isKnotDiagram`
    - `Papers.arxiv_2205_03200.PlanarLinkDiagram.isAlternatingShadingSubset_true_iff_of_isKnotDiagram`

## Source & Attribution

- **Title**: *K-color region select game*
- **Author(s)**: Ahmet Batal, Neslihan Gügümcü
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2205.03200 (`arXiv:2205.03200`, version `v1`, submitted 2022-05-06); arXiv math.GT (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, theorems, and corollaries across Sections 1–5 of `region_select2.tex` (`arXiv:2205.03200v1`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiomatic pillars.

- **Boundary notes**:
  - Corollary 4.5 is formalized with the sharp crossing-count assumption `1 ≤ n` (`isAlternatingShadingSubset_false_iff_of_isKnotDiagram` and `isAlternatingShadingSubset_true_iff_of_isKnotDiagram`), alongside a verified `n = 0` crossingless unknot counterexample (`exists_counterexample_cor4_5_zero`); see `## Formalization Notes`.
  - The region-subset counting statements in Theorems 4.1, 4.6(3), and 5.1 formalize selecting a nonempty set `S : Finset L.Region` (`S.Nonempty`) of shaded or same-sign unshaded regions.
  - Expository figures (the $3$-color $6_2$ example and dual graph illustration in the Introduction and Section 1) are non-theorem illustrations; concrete non-vacuity and sharpness benchmarks are verified in Lean on the $0$-crossing unknot loop, the right-handed trefoil $3_1$, the figure-eight knot $4_1$, and a $4$-crossing reducible trefoil diagram with a Reidemeister-I kink.

## Module Map

- [Papers/arxiv_2205_03200.lean](Papers/arxiv_2205_03200/) — Umbrella module importing all ten submodules.
- [Defs.lean](Papers/arxiv_2205_03200/Defs.lean) — Section 1: smooth link/knot embeddings (`SmoothLinkPresentation`, `SmoothKnotPresentation`), planar link/knot diagrams on $S^2$ via tree-gluing of `PDCode` faces and crossingless loops (`PlanarLinkDiagram`, `ofPlanarKnot`, `ofLoops`), reducible/irreducible crossings (`IsReducibleCrossing`, `IsIrreducibleCrossing`, `doubleRegion`), incidence, dual graph (`dualGraph`, `dualGraph_connected`), $n + 2$ region count on knot diagrams (`card_region_of_isKnotDiagram`), and single-side non-adjacency at reducible crossings.
- [Game.lean](Papers/arxiv_2205_03200/Game.lean) — Section 2: color ring `GameRing k` ($\mathbb{Z}/k\mathbb{Z}$ for finite $k$, $\mathbb{Z}$ for $k = \infty$), vertex-region incidence matrix (`incidenceMatrix`), game versions (`GameVersion`, `.standard`, `.doubleCounting`, `.modCast`) and game matrices (`gameMatrix`), solvability (`IsSolvingPattern`, `IsSolvableConfig`, `IsAlwaysSolvable`), null patterns (`IsNullPattern`), Facts 2.1–2.3, Proposition 2.4 (`isAlwaysSolvable_iff_card_ker_eq`), Proposition 2.5 (`dvd_pow_card_unpushedNullPatterns`, `card_solvableWithoutPushing_eq`, `isAlwaysSolvable_and_unique_of_trivial_unpushed_ker`), and the right-handed trefoil diagram (`trefoilPlanarDiagram`).
- [ComponentExtraction.lean](Papers/arxiv_2205_03200/ComponentExtraction.lean) — Monodromy-orbit component extraction (`orbitSubPDCode`, `componentKnotDiagram`), injective region embedding (`componentRegionEmb`) preserving adjacency and dual-graph distance, and `GameVersion.componentRestrict`.
- [SmoothingOrbit.lean](Papers/arxiv_2205_03200/SmoothingOrbit.lean) — Permutation-triple orbit counts and local double-corner smoothing choice (`doubleCornerSlot`, `smoothSlot`) for resolving reducible crossings.
- [Reduction.lean](Papers/arxiv_2205_03200/Reduction.lean) — Local and iterated smoothing of reducible crossings (`smoothReducibleCrossing`, `reducedEdgeGraph`, `reduceToReduced`, `DiagramReduction`) preserving ambient regions, dual-graph distance, and null-pattern restriction (`GameVersion.reduceRestrict`).
- [AlternatingSign.lean](Papers/arxiv_2205_03200/AlternatingSign.lean) — Section 4.1 preliminaries: checkerboard shading existence (`IsCheckerboardShading`, `exists_isCheckerboardShading`), alternating subsets/signings (`IsAlternatingSigning`, `IsAlternatingShadingSubset`, `IsAlternatingSignDiagram`), Proposition 4.4 (`isAlternatingShadingSubset_false_iff_even_boundary`, `_true_`), Corollary 4.5 (`isAlternatingShadingSubset_false_iff_of_isKnotDiagram`, `_true_` for `1 ≤ n`), `exists_counterexample_cor4_5_zero`, and `trefoilShading`.
- [Solvability.lean](Papers/arxiv_2205_03200/Solvability.lean) — Section 3: balanced vertices (`IsBalancedVertex`), Lemma 3.1 (`isBalancedVertex_of_isNullPattern`), edge push numbers (`edgePushNumber`), Lemma 3.2 (`exists_edgePushNumber_eq_or_neg`, `edgePushNumber_eq_or_neg_of_edge`), Lemma 3.3 (`nullPattern_cornerRegion_eq_or_of_isIrreducibleCrossing`, `exists_nonAdj_incident_eq_of_isIrreducibleCrossing`), Proposition 3.4 (`eq_zero_of_isNullPattern_of_regionAdj`), Theorem 3.5 (`isAlwaysSolvable_of_isKnotDiagram`, `existsUnique_solvingPattern_of_regionAdj`), Theorem 3.6 (`card_ker_gameMatrix_of_isKnotDiagram`), Proposition 3.7 (`card_solvingPatterns_of_isKnotDiagram`), and Proposition 3.8 (`existsUnique_solvingPattern_of_regionAdj_values`, `nullPattern_eq_of_eq_on_regionAdj`, `existsUnique_nullPattern_of_regionAdj_values`).
- [ReducedGame.lean](Papers/arxiv_2205_03200/ReducedGame.lean) — Section 4.0: checkerboard null patterns (`checkerboardNullPattern`, `checkerboardNullPatternEquiv`), Theorem 4.1 (`existsUnique_solvingPattern_zmod2_shaded_unshaded`, `card_solvableWithoutPushing_zmod2_mixed`, `_shaded`, `_unshaded`), region distance (`regionDist`), Lemma 4.2 (`exists_int_nullPattern_eq_add_two_mul`), Theorem 4.3 (`smallestOddPrimeFactor`, `existsUnique_solvingPattern_two_pow_shaded_unshaded`, `existsUnique_solvingPattern_lt_smallestOddPrimeFactor`, `existsUnique_solvingPattern_two_pow_or_lt_smallestOddPrimeFactor`), and the figure-eight knot $4_1$ negative and sharpness witness (`figureEightPlanarDiagram`, `not_isAlternatingSignDiagram_figureEightPlanarDiagram`, `exists_sharpness_smallestOddPrimeFactor_figureEight`).
- [AlternatingGame.lean](Papers/arxiv_2205_03200/AlternatingGame.lean) — Section 4.1: explicit family $\boldsymbol{\ell}_{a,b}$ (`alternatingNullPattern`, `alternatingNullPatternEquiv`), Theorem 4.6 parts (1)–(3) (`existsUnique_solvingPattern_alternating_*`, `card_solvableWithoutPushing_alternating_*`, `two_dvd_pow_of_alternating_unshaded_opp_even`), symmetric shaded-subset corollaries, and the `trefoilPlanarDiagram` integral double-counting benchmark (`trefoilPlanarDiagram_existsUnique_solvingPattern_doubleCounting`).
- [GeneralKnots.lean](Papers/arxiv_2205_03200/GeneralKnots.lean) — Section 5: connectedly reducible parts (`PlanarLinkDiagram.IsConnectedlyReduciblePart`, `reducedComponentPart`, `connectedlyReduciblePartEquiv`), reduced component diagram (`partDiagram`, `partRegionEmb`), Observation (`GameVersion.partRestrict`, `nullPatternPartEquiv`, `unpushedNullPatternsPartEquiv`, `card_unpushedNullPatterns_part_eq`), Theorem 5.1 (`existsUnique_solvingPattern_part_*`, `card_solvableWithoutPushing_part_*`, `two_dvd_pow_of_part_alternating_unshaded_opp_even`), and the $4$-crossing reducible trefoil benchmark (`trefoilWithKinkPlanarDiagram_exists_part_doubleCounting`).

## Verification

The umbrella module builds cleanly with zero `sorry`s and depends solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), verified via:
- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system 'Papers.arxiv_2205_03200'`
- `lake exe axioms --module 'Papers.arxiv_2205_03200'`
