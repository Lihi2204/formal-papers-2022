# Formalization of `arXiv:2201.12496v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Xiaxia Guan, Xian'an Jin, and Tianlong Ma, *"A direct and elementary proof of the well-definedness of the interior and exterior polynomials of hypergraphs"* (`arXiv:2201.12496v1`).

## Formalization Notes

Source: Xiaxia Guan, Xian'an Jin, and Tianlong Ma, *"A direct and elementary proof of the well-definedness of the interior and exterior polynomials of hypergraphs"*, `arXiv:2201.12496v1` (`main.tex`).

### 1. Section 3, Case 3 (External Activity Table 3 and Line 383)

- **Source location (`arXiv:2201.12496v1`)**: `main.tex`, Section 3 (`Proof of Theorem 1`), Case 3, Table 3 (lines 351–364) and summary equation (line 383).
- **Note**:
  1. In Table 3 (lines 358 and 360), under the hypotheses of Case 3 Subcase B ($f_1 = T_{e_{h+1} \to e_h}(f)$ is a hypertree, $f_2 = T_{e_h \to e_{h+1}}(f)$ is not a hypertree, and $e_h$ is externally active in $O$ with respect to $f$), the four entries not covered by Claim $7'$ are transposed between `EA` (externally active) and `EI` (externally inactive):
     - $(f, O)$ at $e_{h+1}$ is printed `EI`, whereas $f_2$ is not a hypertree and Claim $7'$ rules out transfers from $E_1$, so $e_{h+1}$ is **`EA`** (consistent with $\overline{\epsilon}_O(f) = \overline{\epsilon}_{O'}(f) - 1$ on line 335).
     - $(f, O')$ at $e_h$ is printed `EA`, whereas $e_{h+1} <_{O'} e_h$ and $f_1$ is a hypertree, so $e_h$ is **`EI`** (as stated on line 271).
     - $(f^*, O')$ at $e_h$ is printed `EI`, whereas $T_{e_{h+1} \to e_h}(f^*)$ is not a hypertree and Claim $7'$ rules out transfers from $E_1$, so $e_h$ is **`EA`**.
     - $(f^*, O)$ at $e_{h+1}$ is printed `EA`, whereas $e_h <_O e_{h+1}$ and $T_{e_h \to e_{h+1}}(f^*)$ is a hypertree, so $e_{h+1}$ is **`EI`** (as stated on line 274).
  2. On line 383, the summary sentence prints $\overline{\epsilon}_O(f) = \overline{\epsilon}_{O'}(f_1)$ and $\overline{\epsilon}_{O'}(f) = \overline{\epsilon}_O(f_1)$, writing $f_1$ in place of $f^*$.
  (In addition, line 341 writes "$E'$ is also tight at $f^\ast$" where $E''$ is intended.)
- **Lean counterexample**: `Papers.arxiv_2201_12496.tableThreeCounterexample_spec` in [`OrderIndependence.lean`](Papers/arxiv_2201_12496/OrderIndependence.lean) constructs the connected $3$-vertex, $3$-edge hypergraph `Papers.arxiv_2201_12496.tableThreeCounterexampleHypergraph` ($\psi(0) = \{0, 1\}$, $\psi(1) = \psi(2) = \{0, 1, 2\}$, $O : 0 < 1 < 2$, $O' : 0 <' 2 <' 1$, $e_h = 1$, $e_{h+1} = 2$) satisfying every standing and Case 3 Subcase B assumption for the fiber endpoint $f = (0, 0, 2)$ with $f_1 = (0, 1, 1)$ and $f^* = (0, 2, 0)$, and proves in Lean that:
  - $e_{h+1} = 2$ is externally active in $(f, O)$,
  - $e_h = 1$ is not externally active in $(f, O')$,
  - $e_h = 1$ is externally active in $(f^*, O')$,
  - $e_{h+1} = 2$ is not externally active in $(f^*, O)$, and
  - $\overline{\epsilon}_O(f) = 0 \ne 1 = \overline{\epsilon}_{O'}(f_1)$.
- **Formalized statement**: `Papers.arxiv_2201_12496.IsAdjacentEdgeSwap.pair_externalPassivity_sum_eq` in [`AdjacentSwap.lean`](Papers/arxiv_2201_12496/AdjacentSwap.lean) proves the corrected pairing identities $\overline{\epsilon}_O(f) = \overline{\epsilon}_{O'}(f^*)$ and $\overline{\epsilon}_{O'}(f) = \overline{\epsilon}_O(f^*)$ (matching the corrected activity table), and `Papers.arxiv_2201_12496.exteriorPoly_order_independent` in [`OrderIndependence.lean`](Papers/arxiv_2201_12496/OrderIndependence.lean) establishes the main order-independence theorem (Theorem 1) unconditionally for connected hypergraphs.

## Source & Attribution

- **Title**: A direct and elementary proof of the well-definedness of the interior and exterior polynomials of hypergraphs
- **Authors**: Xiaxia Guan, Xian'an Jin, and Tianlong Ma
- **Copyright**: Copyright © 2022 Xiaxia Guan, Xian'an Jin, and Tianlong Ma (retained under license)
- **Source**: <https://arxiv.org/abs/2201.12496> (`arXiv:2201.12496v1`, 2022-01-28, `math.CO`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), <https://creativecommons.org/licenses/by/4.0/> (legalcode: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source preprint and this adapted formalization are provided without warranties of any kind (see Section 5 of <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2201_12496.lean`, `Papers/arxiv_2201_12496/*.lean`, and `Papers/arxiv_2201_12496/README.md`) is an AI-generated adaptation that translates and formalizes the mathematical definitions, lemmas, theorems, and proofs of `arXiv:2201.12496v1` into Lean 4.
- **Non-Endorsement Notice**: No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers **every section, definition, lemma, proposition, theorem, and proof step** of Sections 1–3 of `main.tex` (`arXiv:2201.12496v1`), proved in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms:

- **Hypergraph & polynomial foundations** (`PaperLib.Combinatorics.Hypergraph.Hypertree`, `PaperLib.Combinatorics.Hypergraph.InteriorPolynomial`, `PaperLib.Combinatorics.Hypergraph.ExteriorPolynomial`, `PaperLib.Combinatorics.Polymatroid.Hypergraphical`): edge-indexed finite multi-hypergraphs `MultiHypergraph V E`, bipartite Levi incidence graphs `H.leviGraph`, spanning hypertrees `H.IsHypertree` and `H.hypertrees`, valence transfers `H.CanTransferValence`, internal and external passivity/activity, Kálmán's ordered polynomials `H.interiorPoly` and `H.exteriorPoly`, and the hypergraphical polymatroid `H.toPolymatroid`.
- **Formalization notes**:
  - In `MultiHypergraph V E`, edge indices inhabit an ambient type `E` with active edge finset `H.edges : Finset E`, so hypertree profiles vanish outside `H.edges` (`∀ e ∉ H.edges, g e = 0`), and Theorem 1 is proved across arbitrary linear orders `O₁ O₂ : LinearOrder E` (handling the degenerate `H.verts = ∅` connected case as well as nonempty vertex sets).
  - In Lemma 12, the definition of valence transfer between distinct hyperedges presupposes `e ≠ e₁` in part (1) and `e ≠ e₂` in part (2), which is stated explicitly in `Papers.arxiv_2201_12496.canTransferValence_left_of_lt` and `Papers.arxiv_2201_12496.canTransferValence_right_of_lt`.
  - See `## Formalization Notes` for two typographical discrepancies in Section 3 Case 3 (Table 3 and line 383), verified against `Papers.arxiv_2201_12496.tableThreeCounterexampleHypergraph`.

## Section-to-Module Mapping

All declarations below live in `namespace Papers.arxiv_2201_12496`.

| Source Location | Mathematical Content | Lean Module / Declarations |
|:--- |:--- |:--- |
| Section 1 (lines 63–65) | Connectedness equivalence & spanning-tree degree realization | [`HypertreeRank.lean`](Papers/arxiv_2201_12496/HypertreeRank.lean): `leviGraph_connected_iff_toHypergraph_isConnected`, `isHypertree_iff_exists_spanningTree_degree` |
| Section 1 (lines 65–70) | Hypertrees, valence transfers, activities, interior & exterior polynomials | `PaperLib.Combinatorics.Hypergraph.{Hypertree,InteriorPolynomial,ExteriorPolynomial}` |
| Section 1, Theorem 1 (lines 74–76) | Order-independence of `I_{H}(x)` and `X_{H}(y)` | [`OrderIndependence.lean`](Papers/arxiv_2201_12496/OrderIndependence.lean): `interiorPoly_order_independent`, `exteriorPoly_order_independent` |
| Section 2, Definition 2 (lines 84–87) | Restricted Levi graph `G|_{E'}`, components `c(E')`, excess `μ(E')` | [`HypertreeRank.lean`](Papers/arxiv_2201_12496/HypertreeRank.lean): `leviRestriction`, `leviRestrictionCompCount`, `leviExcess`, `leviExcess_eq_toPolymatroid_rk` |
| Section 2, Theorem 3 (lines 89–97) | Kálmán's necessary hypertree conditions | [`HypertreeRank.lean`](Papers/arxiv_2201_12496/HypertreeRank.lean): `IsHypertree.kalman_conditions` |
| Section 2, Lemma 4 & Remark (lines 99–102) | Cycle-free bipartite subgraph realization of `μ`-bounded profiles | [`HypertreeRank.lean`](Papers/arxiv_2201_12496/HypertreeRank.lean): `exists_isAcyclic_le_leviGraph_of_sum_le_leviExcess`, `isSpanningTreeOfLevi_of_isAcyclic_of_sum_eq` |
| Section 2, Lemmas 5 and 6 (lines 103–110) | `μ(E')` and subset-sum domination hypertree sufficiency | [`HypertreeRank.lean`](Papers/arxiv_2201_12496/HypertreeRank.lean): `isHypertree_of_sum_eq_and_le_leviExcess`, `isHypertree_of_forall_exists_hypertree_sum_le` |
| Section 2, Definition 8 & Theorem 9 (lines 129–135) | Tight edge subsets & intersection–union closure | [`HypertreeRank.lean`](Papers/arxiv_2201_12496/HypertreeRank.lean): `IsTightAt`, `IsTightAt.inter_and_union` |
| Section 2, Lemma 7 (lines 112–126) | Transitivity of valence transfer | [`ValenceTransfer.lean`](Papers/arxiv_2201_12496/ValenceTransfer.lean): `CanTransferValence.trans` |
| Section 2, Lemmas 10 and 11 (lines 138–148) | Transfers into non-tight sets & tight-set transfer criterion | [`ValenceTransfer.lean`](Papers/arxiv_2201_12496/ValenceTransfer.lean): `exists_canTransferValence_of_not_isTightAt`, `canTransferValence_iff_ne_zero_and_forall_not_isTightAt` |
| Section 2, Lemmas 12, 13, and 14 (lines 149–180) | Hypertree-pair transfer monotonicity, non-transfer persistence, activity above `max e₁ e₂` | [`ValenceTransfer.lean`](Papers/arxiv_2201_12496/ValenceTransfer.lean): `canTransferValence_left_of_lt`, `canTransferValence_right_of_lt`, `not_canTransferValence_source_of_lt`, `not_canTransferValence_target_of_lt`, `isInternallyActive_iff_of_max_lt`, `isExternallyActive_iff_of_max_lt` |
| Section 3, Facts 1–2, Claims 1–8', Cases 1–3 (lines 192–384) | Adjacent-swap invariance of activities and Case 1–3 passivity pairing | [`AdjacentSwap.lean`](Papers/arxiv_2201_12496/AdjacentSwap.lean): `IsAdjacentEdgeSwap`, `IsAdjacentEdgeSwap.passivity_eq_of_neither`, `IsAdjacentEdgeSwap.passivity_eq_of_both`, `IsAdjacentEdgeSwap.pair_internalPassivity_sum_eq`, `IsAdjacentEdgeSwap.pair_externalPassivity_sum_eq` |
| Section 3, Conclusion & Table 3 witness (lines 184–190, 351–390) | Fiber aggregation, adjacent-swap & general order-independence, Case 3 witness | [`OrderIndependence.lean`](Papers/arxiv_2201_12496/OrderIndependence.lean): `IsAdjacentEdgeSwap.interiorPoly_eq`, `IsAdjacentEdgeSwap.exteriorPoly_eq`, `interiorPoly_order_independent`, `exteriorPoly_order_independent`, `tableThreeCounterexample_spec` |
