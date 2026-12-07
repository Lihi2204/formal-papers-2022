# Euler Dynamic $H$-Trails in Edge-Colored Graphs (`arXiv:2207.03623v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of *Euler dynamic $H$-trails in
edge-colored graphs* by Hortensia Galeana-Sánchez and Carlos Vilchis-Alfaro
(`arXiv:2207.03623v2`), proved entirely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

All formalizations are based on the compiled source `main.tex`
(`arXiv:2207.03623v2`) by Hortensia Galeana-Sánchez and Carlos Vilchis-Alfaro. Below are the
statement discrepancies and boundary hypotheses identified during formalization, together with
verified finite witnesses in `Papers.arxiv_2207_03623` (`Counterexamples.lean`) and their
repaired formalized counterparts.

### 1. Harary--Nash-Williams Theorem: Isolated Vertices and Empty Edge Set

- **Source (`main.tex:56–63`, `arXiv:2207.03623v2`; citing Harary and Nash-Williams, *Canad. Math. Bull.* 8(6), 1965)**:
  The restated theorem omits the standing hypotheses that `G` has no isolated vertices (assumed in
  Harary--Nash-Williams, Proposition 8) and that `E(G)` is nonempty in part (1). By `main.tex:52`,
  a spanning circuit (respectively Euler trail) is a closed trail containing every vertex of `G`.
- **Witnesses (`Counterexamples.lean`)**:
  - For parts (2) and (3), `hnwIsolatedGraph` (`K₃ ⊔ K₁` on 4 vertices and 3 edges) is simple and
    loopless, with Hamiltonian auxiliary graphs `L₂(K₃ ⊔ K₁) ≅ C₆`
    (`hnwIsolatedGraph_l2Graph_isHamiltonian`) and `L₃(K₃ ⊔ K₁) ≅ C₉`
    (`hnwIsolatedGraph_lnGraph_three_isHamiltonian`), yet admits neither a spanning circuit nor a
    spanning Euler trail (`hnwIsolatedGraph_not_isSupereulerian`,
    `hnwIsolatedGraph_not_isSpanningEulerian`) because vertex `3` is isolated.
  - For part (1), `k1Graph` (`K₁` on 1 vertex and 0 edges) is spanning Eulerian via the nil walk at
    `0` (`k1Graph_isSpanningEulerian`), while `L_n(K₁)` has no vertices and is not Hamiltonian
    (`k1Graph_not_lnGraph_isHamiltonian`, `k1Graph_not_l2Graph_isHamiltonian`).
- **Repair (`HararyNashWilliams.lean`)**:
  `hararyNashWilliams_eulerian_to_hamiltonian` assumes `(hE : E(G).Nonempty)`, and
  `hararyNashWilliams_hamiltonian_to_eulerian`, `hararyNashWilliams_eulerian_iff`,
  `hararyNashWilliams_supereulerian_iff`, and `hararyNashWilliams_supereulerian_iff_lnGraph_two`
  assume `(hnoiso : ∀ v ∈ V(G), (G.incidenceSet v).Nonempty)`.

### 2. Matching Criterion for Non-Single-Block Partitions

- **Source (`main.tex:546–548`, `arXiv:2207.03623v2`)**:
  Claims that `E(G)` partitions into closed dynamic `H`-trails (none of single-block form
  `(x, a₁, ..., a_l, y)` with `l ≥ 2`) if and only if `L₂^H(G)` contains a **nonempty** matching
  `M` satisfying the parallel-class condition, without assuming `E(G) ≠ ∅`.
- **Witness (`Counterexamples.lean`)**:
  `k1Graph_partition_and_no_nonempty_matching` shows on `k1Graph` (`E(K₁) = ∅`) that `E(K₁)`
  admits the empty `0`-part partition while `L₂^H(K₁)` has no vertices and thus no nonempty
  matching.
- **Repair (`MatchingCriteria.lean`)**:
  `exists_partition_nonSingleBlock_iff_matching` includes `(hE : E(G).Nonempty)` for the nonempty
  matching conclusion, and `exists_partition_nonSingleBlock_iff_matching_allowEmpty` states the
  unconditional equivalence dropping both nonemptiness conditions.

### 3. Complete `k_u`-Partite Matching Criterion

- **Source (`main.tex:695–697`, `arXiv:2207.03623v2`)**:
  Assumes `G` is connected and every vertex transition graph `G_u` is complete `k_u`-partite for
  some `k_u ∈ ℕ \ {1}`. While Section 2 (`main.tex:105`) introduces multipartite graphs with "some
  positive integer `k`", the convention `0 ∈ ℕ` permits `k_u = 0 ∈ ℕ \ {1}`.
- **Witness (`Counterexamples.lean`)**:
  `k1Graph_connected` shows `k1Graph` is connected, and
  `k1Graph_zeroPartite_matching_without_trail` shows `G_0` is complete `0`-partite and `M = ⊥`
  vacuously satisfies the matching condition in `L₂^H(K₁)`, yet `K₁` admits no closed Euler dynamic
  `H`-trail.
- **Repair (`MultipartiteTrails.lean`)**:
  `hasClosedEulerDynamicHTrail_iff_matching_of_completeKPartite` assumes `2 ≤ k` (excluding `k = 0`),
  which guarantees `E(G).Nonempty`.

### 4. Complete `k`-Partite `H`-Trail Criterion and Kotzig's Theorem

- **Source (`main.tex:69–71, 83–85, 911–946`, `arXiv:2207.03623v2`; citing Kotzig, *Mat. Časopis* 18(1), 1968, and Galeana-Sánchez et al., *Graphs and Combinatorics* 35(5), 2019)**:
  Both statements omit `E(G) ≠ ∅` (and  writes `k_u ∈ ℕ`, permitting
  `k_u = 0` when `0 ∈ ℕ`). In the paper's definitions (`main.tex:65, 73, 909`), closed `H`-walks
  and closed properly colored trails are nonempty walks (`k ≥ 1`).
- **Witnesses (`Counterexamples.lean`)**:
  On `k1Graph` (`k1Graph_hasEulerianCircuit`, `k1Graph_isSpanningEulerian`),
  `k1Graph_completeZeroPartite_without_closedEulerHTrail` and
  `k1Graph_colorDegree_le_without_closedProperlyColoredEulerTrail` show that the part-size and
  color-degree inequalities hold vacuously (`0 ≤ 0`), while no nonempty closed Euler `H`-trail or
  nonempty properly colored closed Eulerian trail exists.
- **Repair (`Corollaries.lean`)**:
  `exists_closedEulerHTrail_iff_of_completeKPartite`,
  `exists_closedEulerHTrail_iff_of_isSpanningEulerian`,
  `kotzig_closedProperlyColoredEulerTrail_iff`,
  `kotzig_closedProperlyColoredEulerTrail_iff_of_isSpanningEulerian`, and
  `kotzig_closedProperlyColoredEulerTrail_iff_fintype` assume `(hE : E(G).Nonempty)`.

### 5. Closed `H`-Walk Wraparound Index Typo

- **Source (`main.tex:73`, `arXiv:2207.03623v2`)**:
  For a walk `W = (v₀, e₀, v₁, ..., e_{k-1}, v_k)`, the text defines `W` to be closed when
  `v₀ = v_k` and `c(e_{k-2})c(e₀) ∈ E(H)`. The subscript `e_{k-2}` is a typographical slip for the
  last edge `e_{k-1}` (`c(e_{k-1})c(e₀) ∈ E(H)`), which is how the condition is applied in
  `main.tex:268` and throughout Section 3.
- **Formalization (`Defs.lean`)**:
  `IsClosedHWalk` implements the intended last-to-first wraparound condition
  `H.Adj (c (p.edgesAttach.getLast hne)).1 (c (p.edgesAttach.head hne)).1` with `p ≠ .nil`.

## Source & Attribution

- **Title**: *Euler dynamic H-trails in edge-colored graphs*
- **Author(s)**: Hortensia Galeana-Sánchez, Carlos Vilchis-Alfaro
- **Copyright**: Copyright © 2022 Hortensia Galeana-Sánchez, Carlos Vilchis-Alfaro (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.03623 (`arXiv:2207.03623v2`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Overview

All definitions, intermediate lemmas, main theorems, corollaries, and TikZ counterexamples from
`main.tex` (`arXiv:2207.03623v2`) are formalized in
`namespace Papers.arxiv_2207_03623` on top of canonical `Mathlib` (`Graph`, `SimpleGraph`,
`Matching`, `Tutte`, `Hamiltonian`, `CompleteMultipartite`), `TauCeti` (`Graph.Walk`), and
`PaperLib` (`PaperLib.Combinatorics.Graph.Eulerian`) carriers, strictly under standard
Lean axioms.

Minor omitted boundary hypotheses in the source statements (no isolated vertices in
Harary--Nash-Williams, `E(G).Nonempty` and `2 ≤ k_u` on empty-edge `K₁`, and the wraparound index
typo `c(e_{k-2})` for `c(e_{k-1})`) are repaired and backed by explicit finite witnesses in
`## Formalization Notes` and [`Counterexamples.lean`](Papers/arxiv_2207_03623/Counterexamples.lean).

## Module Map

- [`../arxiv-2207.03623.lean`](Papers/arxiv_2207_03623/) — Top-level `public import` umbrella
  for `Papers.arxiv_2207_03623`.
- [`Preliminaries.lean`](Papers/arxiv_2207_03623/Preliminaries.lean) — Tutte's proper-subset theorem (`tutte_properSubset`),
  alternating even-cycle decomposition of disjoint perfect matchings (`union_perfect_matchings`),
  complete `k`-partite partitions and perfect-matching criterion
  (`completeKPartite_perfectMatching_iff`), `IsSupereulerian`, and `IsSpanningEulerian`.
- [`Defs.lean`](Papers/arxiv_2207_03623/Defs.lean) — Parallel edges (`Parallel`), vertex transition graphs
  (`transitionGraph`), `H`-walks and `H`-trails (`IsHWalk`, `IsHTrail`, `IsClosedHWalk`,
  `IsClosedHTrail`, `IsClosedEulerHTrail`), `IsClosedProperlyColoredWalk`, parallel blocks
  (`ParallelBlock`), dynamic `H`-walks/trails (`DynamicHWalk`, `HasClosedEulerDynamicHTrail`),
  cyclic vertex rotations (`rotateToVert`), and `Walk` conversions (`ofClosedHWalk`,
  `toClosedHWalk`).
- [`DartCycle.lean`](Papers/arxiv_2207_03623/DartCycle.lean) — Cyclic directed-dart sequences (`DynamicStep`,
  `IsValidDartCycle`, `DynamicDartSeq`) and the bijection modulo cyclic rotation
  (`closedDynamicHTrailClassEquivDartCycle`).
- [`AuxiliaryGraph.lean`](Papers/arxiv_2207_03623/AuxiliaryGraph.lean) — Colored auxiliary graphs `L₂^H(G)` (`L2H`) and
  `L_n^H(G)` (`LnH`), the joint matching `M_J` (`jointMatching`), and Harary--Nash-Williams
  auxiliary graphs `L₂(G)` (`L2Graph`) and `L_n(G)` (`LnGraph`).
- [`AlternatingCycle.lean`](Papers/arxiv_2207_03623/AlternatingCycle.lean) — Alternating cycles in `L₂^H(G)` relative to
  `jointMatching` (`IsAlternatingCycle`) and the trail-to-cycle construction (`trailToCycle`,
  `trailToCycle_isEuler_iff`).
- [`CycleBijection.lean`](Papers/arxiv_2207_03623/CycleBijection.lean) — Cycle-to-trail construction (`cycleToTrail`),
  bijection theorem (`closedDynamicHTrailEquivAlternatingCycle`,
  `alternatingCycleSubgraphEquiv`), and the disjoint perfect-matching partition theorem
  (`exists_perfectMatching_disjoint_jointMatching_iff`).
- [`HararyNashWilliams.lean`](Papers/arxiv_2207_03623/HararyNashWilliams.lean) — Direct proofs of the three
  Harary--Nash-Williams characterizations on `L_n(G)` and `L₂(G)`
  (`hararyNashWilliams_eulerian_to_hamiltonian`, `hararyNashWilliams_hamiltonian_to_eulerian`,
  `hararyNashWilliams_eulerian_iff`, `hararyNashWilliams_supereulerian_iff`).
- [`HamiltonianLn.lean`](Papers/arxiv_2207_03623/HamiltonianLn.lean) — Characterization of closed Euler dynamic
  `H`-trails via Hamiltonicity of `L_n^H(G)` for `n ≥ 3`
  (`hasClosedEulerDynamicHTrail_iff_forall_isHamiltonian`,
  `hasClosedEulerDynamicHTrail_iff_isHamiltonian_of`).
- [`MatchingCriteria.lean`](Papers/arxiv_2207_03623/MatchingCriteria.lean) — Localized matchings `matchingAt` (`M_x`),
  parallel-edge partition sets `matchingSetA`–`matchingSetD`, and the non-single-block partition
  matching criterion (`exists_partition_nonSingleBlock_iff_matching`,
  `exists_partition_nonSingleBlock_iff_matching_allowEmpty`).
- [`MultipartiteTrails.lean`](Papers/arxiv_2207_03623/MultipartiteTrails.lean) — Trail merging and matching criterion when
  every vertex transition graph is complete `k_u`-partite with `k_u ≥ 2`
  (`merge_closedDynamicHTrails_of_completeKPartite`,
  `hasClosedEulerDynamicHTrail_iff_matching_of_completeKPartite`).
- [`Corollaries.lean`](Papers/arxiv_2207_03623/Corollaries.lean) — Simple-graph equivalence
  (`hasClosedEulerDynamicHTrail_iff_of_simple`), closed `H`-trail partition criterion
  (`forall_transitionGraph_perfectMatching_iff_partition_closedHTrails`), complete `k`-partite
  closed Euler `H`-trail criterion (`exists_closedEulerHTrail_iff_of_completeKPartite`), and
  Kotzig's theorem (`kotzig_closedProperlyColoredEulerTrail_iff`).
- [`Counterexamples.lean`](Papers/arxiv_2207_03623/Counterexamples.lean) — Finite verified witnesses for Figure 1
  (`fig1Graph`), Figure 2 (`fig2Graph`), Figure 4 (`fig4Graph`), `K₃ ⊔ K₁` (`hnwIsolatedGraph`),
  and `K₁` (`k1Graph`).
