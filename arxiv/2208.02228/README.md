# 5-Coloring Reconfiguration of Planar Graphs with No Short Odd Cycles

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *5‐Coloring reconfiguration of planar graphs with no short odd cycles*
- **Author(s)**: Daniel W. Cranston, Reem Mahmoud
- **Copyright**: Copyright © 2023 Daniel W. Cranston, Reem Mahmoud (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.02228 (`arXiv:2208.02228v3`); DOI: https://doi.org/10.1002/jgt.23064; Journal of Graph Theory (Rank #106)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete Lean 4 formalization of every definition, claim, lemma,
corollary, and theorem compiled in `main7.tex` (Cranston & Mahmoud,
`arXiv:2208.02228`, DOI: `10.1002/jgt.23064`). Every theorem and lemma is proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s, no
custom axioms, and no external megatheorem or open-conjecture assumptions.

The Main Theorem shows that for every finite planar graph $G$ on $n = |V(G)|$ vertices with no
$3$-cycles and no $5$-cycles, the $5$-coloring reconfiguration graph $\mathcal{C}_5(G)$ is
connected (`IsKMixing G 5`) and satisfies both `(G.recoloringGraph (Fin 5)).ediam ≤ 4n^2` and
`(G.recoloringGraph (Fin 5)).diam ≤ 4n^2`, proved via strong induction on $n$ showing that any two
proper $5$-colorings are connected by a recoloring sequence that recolors each vertex at most $4n$
times.

## Module Map

- [`Papers/arxiv_2208_02228.lean`](Papers/arxiv_2208_02228/): Root export module importing all
  formalized paper components.
- [`Defs.lean`](Papers/arxiv_2208_02228/Defs.lean): Short-odd-cycle predicates (`NoThreeCycle`, `NoFiveCycle`,
  `NoShortOddCycles`), minimum degree (`minDeg`), faces and boundary incidence multiplicities
  (`Face`, `faceLength`, `faceVertexSet`, `faceIncidenceCount`), separating cycles
  (`IsSeparatingCycle`, `IsJordanSeparatingSevenCycle`), Type 1 and Type 2 plane graph predicates,
  vertex levels $V_1$–$V_4$, opposite faces (`HasThreeDistinctFaces`, `oppositeFace`), good
  neighbors/vertices (`IsGoodNeighbor`, `IsGoodVertex`), and diagonal `4`-face contraction lemmas.
- [`RecoloringStep.lean`](Papers/arxiv_2208_02228/RecoloringStep.lean): Inductive reconfiguration primitives—degree-at-most-`2`
  lookahead extension (`exists_recoloringSeq_of_ncard_neighborSet_le_two`), reducible-pair
  pre-alignment (`exists_recoloringSeq_align_pair`), contraction coloring descent and lifting, and
  the good-pair step (`exists_recoloringSeq_of_good_pair`).
- [`PlanarEquiv.lean`](Papers/arxiv_2208_02228/PlanarEquiv.lean): Planarity equivalences connecting topological planarity,
  Wagner planarity, and combinatorial genus-`0` rotation systems (`IsPlanarMap`), plus
  connected-component plane-graph restriction and contraction lifting.
- [`DischargingBase.lean`](Papers/arxiv_2208_02228/DischargingBase.lean): Rational discharging charges, Euler's formula total
  charge conservation (`sum_finalCharge_eq_neg_eight`), non-boundary vertex and face final charge
  bounds, and outer `7`-face cyclic traversal.
- [`Discharging.lean`](Papers/arxiv_2208_02228/Discharging.lean): Degree-`2` outer-face path lemma (`claim_deg2_pair`) and
  Type 1 / Type 2 Euler discharging Key Lemma (`key_lemma_type1`, `key_lemma_type2`, `key_lemma`).
- [`InnermostCycle.lean`](Papers/arxiv_2208_02228/InnermostCycle.lean): Induced plane graph $(C_{\mathrm{in}}, R_{\mathrm{in}}, f_0)$
  inside a Jordan-separating `7`-cycle (`isTypeTwoPlaneGraph_interiorRotationScheme`) and existence
  of an innermost Jordan-separating `7`-cycle (`exists_innermost_jordanSeparatingSevenCycle`).
- [`SeparatingCycles.lean`](Papers/arxiv_2208_02228/SeparatingCycles.lean): Unified `7`-cycle separation across an incident
  `4`-face (`exists_isJordanSeparatingSevenCycle_of_fourFace`), goodness transfer from
  $C_{\mathrm{in}}$ (`isGoodNeighbor_of_cin`), non-coincidence of `4`-face neighbors on $C$
  (`not_both_fourFace_neighbors_mem_cycle`), and $C_5$-freeness of diagonal contractions.
- [`Examples.lean`](Papers/arxiv_2208_02228/Examples.lean): Concrete intended-domain plane graph witnesses on the `8`-vertex
  cube (`cubeGraph`, Type 1) and the `11`-vertex subdivided cube (`subdividedCubeGraph`, Type 2).
- [`MainTheorem.lean`](Papers/arxiv_2208_02228/MainTheorem.lean): Corollary 2 (`corollary_goodVertex_connected`,
  `corollary_goodVertex`), the Main Theorem (`exists_recoloringSeq_le_four_mul_card`,
  `main_theorem_isPlanarMap`, `main_theorem_isTopologicallyPlanar`,
  `main_theorem_isWagnerPlanar`), and joint witness applications.
- `## Formalization Notes`: Formalization notes log (`None.`).

## Result Correspondence

| Source item (`main7.tex`) | Lean declaration(s) (`Papers.arxiv_2208_02228`) |
|:--- |:--- |
| Main Theorem, topological/planar graph (lines 161–165) | `main_theorem_isTopologicallyPlanar`, `main_theorem_isWagnerPlanar`, `recoloringGraph_diam_le_of_isTopologicallyPlanar` |
| Charge sum identity  (lines 244–249) | `sum_initialCharge_eq_neg_eight`, `sum_finalCharge_eq_neg_eight` |
| Claim 1  (lines 289–296) | `claim_deg2_pair`, `claim_deg2_pair_with_len` |
| Key Lemma `\hypertarget{key-lemma}` (lines 227–232) | `key_lemma_type1`, `key_lemma_type2`, `key_lemma` |
| Corollary 2  (lines 452–461) | `corollary_goodVertex_connected`, `corollary_goodVertex` |
| Main Theorem, plane graph & `≤ 4n` per-vertex bound (lines 665–795) | `exists_recoloringSeq_le_four_mul_card`, `isKMixing_five_of_isPlanarMap`, `recoloringGraph_ediam_le_of_isPlanarMap`, `recoloringGraph_diam_le_of_isPlanarMap`, `main_theorem_isPlanarMap` |
