# Cycles of Length 3 and 4 in Edge-Colored Complete Graphs with Restrictions in the Color Transitions

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Cycles of length 3 and 4 in edge-colored complete graphs with restrictions in the color transitions*
- **Author(s)**: Hortensia Galeana-Sánchez, Felipe Hernández-Lorenzana, Rocío Sánchez-López
- **Copyright**: Copyright © 2022 Hortensia Galeana-Sánchez, Felipe Hernández-Lorenzana, Rocío Sánchez-López (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.01699 (`arXiv:2207.01699v2`); arXiv math.CO (2022, updated 2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization Code License**: Apache License 2.0 (`Apache-2.0`)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All definitions, propositions, lemmas, theorems, corollaries, tightness constructions, and separation witnesses of `arXiv:2207.01699` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or external pillar assumptions.

Simple graphs $G$ and complete graphs $K_n$ are modeled on arbitrary finite vertex types `V` via `SimpleGraph V` and `(⊤ : SimpleGraph V)`, edge colorings via `G.EdgeLabeling C` and `TopEdgeLabeling V C`, and color-transition graphs possibly with loops $H$ via symmetric directed graphs `H : Digraph C` satisfying `hH : H.IsSymmetric` (with loopless complete transition graphs $K_C$ modeled by `(⊤ : SimpleGraph C).toDigraph`). All paper-specific declarations reside inside `namespace Papers.arxiv_2207_01699`.

## Mathematical Overview & Main Results

Given a symmetric transition graph $H$ (possibly with loops) and an $H$-coloring $c : E(G) \to V(H)$:

1. **Kotzig's Auxiliary Graph and Color-Transition Obstructions** (`Defs.lean`):
   - `kotzigGraph H c x` models $G_x$ on `G.incidenceSet x`, with distinct incident edges adjacent precisely when their colors are adjacent in $H$, accompanied by its neighbor-set isomorphism `kotzigGraphIsoNeighbor` to `kotzigNeighborGraph H c x`.
   - `IsHWalk`, `IsHPath`, `IsHCycle`, `IsHPancyclic`, and `IsHVertexPancyclic` formalize transition-compatible walks, paths, cycles, and (vertex-)pancyclicity; `IsWalkObstructionAt`, `IsTwoStepObstruction`, `IsCycleObstructionAt`, and `cycleObstructionCount` formalize transition obstructions along walks and closed cycles, together with the 5-way and 4-way equivalences `obs_equiv_tfae` and `obs_equiv4_tfae`.
   - `HasHDependence` and `exists_inducedPartiteNumber_le_of_hasHDependence` formalize the tournament orientation argument (`tournament_card_sub_one_div_two_le_maxOutDegree`) bounding the induced complete-multipartite part count $l_a^D \le (|A| + 1) / 2$ on $D = G[A]$.

2. **Yeo's Theorem on Properly Colored Cycles** (`YeoTheorem.lean`):
   - `yeo_exists_isYeoVertex` and `yeo_theorem` prove Yeo's characterization of finite nonempty edge-colored simple graphs containing no properly colored cycle via Tutte's perfect matching theorem and Kotzig's unique-perfect-matching bridge theorem (`kotzig_exists_bridge_of_unique_isPerfectMatching`).

3. **Length-3 $H$-Cycles, Length-4 $H$-Cycles, and Properly Colored Specializations** (`ThreeCycles.lean`, `FourCyclesSmall.lean`, `FourCyclesLarge.lean`, `FourCycles.lean`):
   - **Length-3 $H$-cycles (`exists_isHCycle_length_three`)**: In an $H$-colored $K_n$ ($n \ge 3$) whose local Kotzig graphs $G_x$ are complete $k_x$-partite with $k_x \ge (n + 1)/2$ and with no $3$-obstructed $4$-cycle, every vertex lies on an $H$-cycle of length $3$.
   - **Length-4 $H$-cycles for $4 \le n < 9$ (`exists_isHCycle_length_four_of_lt_nine`)**: Under the same hypotheses for $4 \le n < 9$, every vertex lies on an $H$-cycle of length $4$.
   - **Length-4 $H$-cycles for $n \ge 9$ (`exists_isHCycle_length_four_of_nine_le`) and all $n \ge 4$ (`exists_isHCycle_length_four`)**: Adding the exclusion of $2$-obstructed $3$-cycles yields an $H$-cycle of length $4$ through every vertex for $n \ge 9$, and hence for all $n \ge 4$.
   - **Properly colored cycles (`exists_isProperlyColoredCycle_length_three`, `exists_isProperlyColoredCycle_length_four`)**: Specializing $H$ to `(⊤ : SimpleGraph C).toDigraph` recovers the Fujita–Magnant color-degree threshold $\delta^c(x) \ge (n + 1)/2$ for properly colored $3$-cycles ($n \ge 3$) and $4$-cycles ($n \ge 4$).

4. **Sharpness and Separation Witnesses** (`TightnessExamples.lean`, `ThreeCycles.lean`, `FourCyclesLarge.lean`):
   - `fourVertex_tightness_summary` ($K_4$, `Fin 4`) shows $k_x \ge (n + 1)/2$ cannot be relaxed to $k_x = 2$.
   - `sevenVertex_tightness_summary` ($K_7$, `Fin 7`) shows the exclusion of $3$-obstructed $4$-cycles cannot be dropped even when $k_x = 4 \ge (7 + 1)/2$ at every vertex.
   - `fiveVertex_nonvacuity_and_proper_separation` ($K_5$, `Fin 5`) and `nineVertex_nonvacuity_and_proper_separation` ($K_9$, `Fin 9`) exhibit genuinely looped two-color transition labelings satisfying every hypothesis of the length-$3$ and length-$4$ $H$-cycle theorems in both the $4 \le n < 9$ and $n \ge 9$ regimes while having color degree $\delta^c(x) \le 2 < (n + 1)/2$ everywhere and zero properly colored cycles of any length.

## Section-to-Module Mapping

| Paper Section & Items (`arXiv:2207.01699`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1: Theorem 1.1 (Yeo's theorem) | `Papers/arxiv_2207_01699/YeoTheorem.lean` | `kotzig_exists_bridge_of_unique_isPerfectMatching`, `IsYeoVertex`, `yeo_exists_isYeoVertex`, `yeo_theorem` |
| Section 1: Definition 1.1 (Kotzig's graph $G_x$), $H$-walks/paths/cycles, $H$-(vertex-)pancyclicity, Observation 1.1, Observation 1.2, Proposition 1.1 | `Papers/arxiv_2207_01699/Defs.lean` | `kotzigGraph`, `kotzigNeighborGraph`, `IsHWalk`, `IsHPath`, `IsHCycle`, `IsHPancyclic`, `IsHVertexPancyclic`, `obs_equiv_tfae`, `obs_equiv4_tfae`, `tournament_card_sub_one_div_two_le_maxOutDegree` |
| Sections 2–3: Complete $k$-partite graphs, Observation 3.1, Notation 3.1, Notation 3.2, Lemma 3.1, Proposition 3.1 | `Papers/arxiv_2207_01699/Defs.lean` | `IsCompleteKPartite`, `completePartiteParts`, `completePartiteNumber`, `inducedPartiteNumber`, `kotzigGraph_induce_isCompleteMultipartite`, `HasHDependence`, `HasHDependence.subset`, `exists_inducedPartiteNumber_le_of_hasHDependence` |
| Section 4: Observation 4.1, Theorem 1.2, Corollary 4.1 | `Papers/arxiv_2207_01699/ThreeCycles.lean` | `not_obstruction_and_or_of_not_samePart`, `not_obstruction_and_or_of_diff_parts`, `exists_isHCycle_length_three`, `exists_isProperlyColoredCycle_length_three` |
| Section 4: Observation 4.2 (Figure 1), Observation 4.3 (Figure 2), Remark 4.1 (Figure 3) | `Papers/arxiv_2207_01699/TightnessExamples.lean`, `Papers/arxiv_2207_01699/ThreeCycles.lean` | `fourVertex_tightness_summary`, `sevenVertex_tightness_summary`, `fiveVertex_nonvacuity_and_proper_separation` |
| Section 4: Theorem 1.3 ($4 \le n < 9$) | `Papers/arxiv_2207_01699/FourCyclesSmall.lean` | `exists_isHCycle_length_four_of_lt_nine_completePartiteNumber`, `exists_isHCycle_length_four_of_lt_nine`, `exists_isHCycle_length_four_of_lt_nine_mem_support` |
| Section 4: Theorem 1.4 ($n \ge 9$) and `Fin 9` looped witness | `Papers/arxiv_2207_01699/FourCyclesLarge.lean` | `exists_isHCycle_length_four_of_nine_le_completePartiteNumber`, `exists_isHCycle_length_four_of_nine_le`, `nineVertex_nonvacuity_and_proper_separation` |
| Section 1 & Section 4: Corollary 1.1, Definition 4.1, Observation 4.4, Corollary 4.2 | `Papers/arxiv_2207_01699/Defs.lean`, `Papers/arxiv_2207_01699/FourCycles.lean` | `exists_isHCycle_length_four`, `colorDegree_eq_ncard_image_incidenceSet`, `completePartiteNumber_kotzigGraph_toDigraph_top`, `exists_isProperlyColoredCycle_length_four` |

## Formalization Notes

- **Explicit nonemptiness and finiteness in Proposition 3.1**: In the $H$-dependence bound (`exists_inducedPartiteNumber_le_one_of_hasHDependence`, `exists_inducedPartiteNumber_le_of_hasHDependence`, and `exists_inducedPartiteNumber_le_div_two_of_hasHDependence` in `Defs.lean`), the implicit graph-theoretic hypotheses `A.Nonempty` and `A.Finite` are stated explicitly so that the induced subgraph $D = G[A]$ has a well-defined finite vertex set and at least one vertex $a \in A$.
