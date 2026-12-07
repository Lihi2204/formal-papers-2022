# Computing Persistence Diagram Bundles (`arXiv:2210.06424v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of Abigail Hickok, *Computing Persistence Diagram
Bundles* (`arXiv:2210.06424v2`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

**Paper**: Abigail Hickok, *Computing Persistence Diagram Bundles*, `arXiv:2210.06424v2` (2022).

None.

## Source & Attribution

- **Title**: *Computing Persistence Diagram Bundles*
- **Author(s)**: Abigail Hickok
- **Copyright**: Copyright © 2022 Abigail Hickok (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.06424 (`arXiv:2210.06424v2`); arXiv math.AT
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, constructions, lemmas, propositions, and algorithmic correctness
results in `arXiv:2210.06424v2` are formalized under standard Lean axioms:

1. **Persistent Homology, Vineyards, and PD Bundles (Section 2)**:
   - Filtration functions, face-compatible and filtration-compatible simplex indexings
     (`def:spx_idx_general`, `def:spx_indexing`), lexicographic induced simplex indexings
     $\mathrm{idx}_f$ (`def:idx_f`), ordered $\mathbb{Z}/2\mathbb{Z}$ boundary matrices, $RU$
     decompositions, `(birth, death)` simplex pairs, unpaired birth simplices, persistence diagrams
     in $\overline{\mathbb{R}}^2$, and homological invariance across compatible indexings bridged to
     persistent simplicial Betti numbers (`sec:PH`).
   - $1$-parameter filtrations, vineyards, intermediate-value crossing existence, and the
     piecewise-linear edge-interpolation crossing formula (`sec:vineyards`).
   - General and constant-complex fibered filtrations, persistence diagram bundle total spaces in
     $B \times \overline{\mathbb{R}}^2$ with continuous bundle projections $\pi : E \to B$
     (`def:pdbundle`), piecewise-linear fibered filtrations on geometric realizations
     `B.Realization`, equal-value loci $I(\sigma, \tau)$ (`eq:Idef`), the polyhedral subdivision
     wall set (`eq:partition`), local and preconnected-cell constancy of $\mathrm{idx}_f$ and
     `(birth, death)` templates (`prop:polyhedrons_constant`), and closed-polyhedron template
     evaluation valid up to and including cell boundaries (`sec:pd_bundle`).

2. **Three-Part Piecewise-Linear PD Bundle Algorithm & Higher Dimensions (Section 3)**:
   - Four-way classification of $I(\sigma, \tau) \cap \Delta$ on triangles and arbitrary simplices,
     Genericity Assumptions (1) and (2), non-vertex interior chord dichotomy, and uniqueness of the
     unordered simplex pair per generic chord (`sec:2D`).
   - Step 1 restriction of $f$ to $1$-skeleton edges as $1$-parameter vineyards matching
     `plEdgeInterp` and mapping the open-interval crossing time to `edgeZeroPoint`
     (`sec:findpolygons`).
   - Step 2 dual-graph walk propagation of `(idx, R, U, pairs, unpaired)` states across both generic
     single-transposition walls (via Cohen-Steiner--Edelsbrunner--Morozov four-case vineyard $RU$
     updates) and general multi-transposition walls, together with polygon-merging template
     invariance when `(birth, death)` pairs do not change (`sec:simplexpairs`).
   - Step 3 point-location template evaluation (`PDBundleAtlas`, `queryPDBundleOffDiagonal`,
     `queryPDBundleSet`) recovering the exact off-diagonal persistence diagram multiset, extended
     diagram set, and bundle total-space fiber at every base point $p \in B$ (`sec:query`).
   - Higher-dimensional generalization (`sec:high`): convex polyhedrality of $P_{\sigma, \tau,
     \Delta}$ in simplex coordinates, inductive codimension-one facet boundary decomposition, and
     exact determination of $P_{\sigma, \tau, \Delta}$ as the convex hull of its $1$-skeleton edge
     intersections.

3. **Non-Generic Technical Analysis & Step 1 / Step 2 Modifications (Appendix A)**:
   - Relative-order swaps along interior chords (`SwapsAlongChord`) and shared interior edges
     (`SwapsAlongInteriorEdge`), vertex detection along edges (`def:edge_detection`), segment
     detection in triangles, and both parts of Lemma A.3 (`lem:linesegs`): exact equivalence with
     triangle detection for interior chords, and exact equivalence with exclusive-or (`Xor`)
     detection across the two incident triangles for shared interior edges.
   - Lemma A.4 (`lem:multiple_trans`): existence of adjacent inverted pairs and decomposition of any
     inversion-set representation into adjacent transpositions transforming $\mathrm{idx}_f(\cdot,
     p_1)$ into $\mathrm{idx}_f(\cdot, p_2)$.
   - Modified Step 1 dictionaries $\mathcal{D}_1, \mathcal{D}_2, \mathcal{D}_3$ and the XOR
     interior-edge toggle producing the exact inversion queue (`sec:step1mods`), coupled to the
     modified Step 2 rotation-queue vineyard $RU$-update algorithm proved to terminate within
     $m(m + 1)/2$ steps with exact target indexing, $RU$ decomposition, and persistence pairing
     (`sec:step2mods`).

4. **Asymptotic Runtime Remarks and Open Discussion Questions**:
   - Informal big-$\mathcal{O}$ space and time complexity remarks referencing external
     computational-geometry data structures (DCEL representations, Bentley--Ottmann plane sweep,
     incremental segment insertion, and slab-and-persistence point-location search trees in
     Section 3) and the open future-direction discussion in Section 4 (`conclusions.tex`, e.g.,
     approximating smooth filtrations or tracking generators) carry no additional theorem
     obligations; all underlying mathematical and algorithmic correctness claims are formalized.

## Module Structure

### Reusable Persistent Homology Library (`PaperLib/AlgebraicTopology/PersistentHomology/`)

| Module | Contents |
|:--- |:--- |
| `RUDecomposition.lean` | Pivot map `Matrix.colLow`, `Matrix.IsLowReduced`, `Matrix.IsRUDecomposition`, pivot uniqueness, and column-reduction existence |
| `BoundaryPairing.lean` | Compatible simplex indexings, `orderedBoundaryMatrix` ($D^2 = 0$), `persistencePairing`, and consecutive simplex dimensions |
| `PairingBettiBridge.lean` | Homological bridge from $RU$ pivot pairings to `persistentSimplicialBetti` and alternating Betti multiplicity formulas |
| `VineyardUpdate.lean` | Swap permutation matrices, elementary transvections over `ZMod 2`, and `Matrix.vineyardUpdateR` / `Matrix.vineyardUpdateU` |
| `VineyardTransposition.lean` | Four-case `colLow` vineyard transposition update theorem and bounded pair-change corollaries |

### Paper Formalization (`Papers/arxiv_2210_06424/` and `Papers/arxiv_2210_06424.lean`)

| Module | Paper Sections | Key Declarations |
|:--- |:--- |:--- |
| `PiecewiseLinear.lean` | §§2.3, 3.1, 3.2 | `IsSimplicialPiecewiseLinear`, `isSimplicialPiecewiseLinear_iff_eq_barycentricExtend`, `simplexZeroLocus_eq_convexHull_edge_intersections`, `simplexZeroLocus_triangle_classification`, `simplexZeroLocus_triangle_of_vertex_ne_zero` |
| `Defs.lean` | §§2.1, 2.2, 2.3 | `inducedSimplexIndexing`, `offDiagonalPersistenceDiagram_eq_of_isCompatible`, `exists_eq_of_inducedOneParamIndexing_ne`, `plEdgeInterp_eq_iff`, `FiberedFiltration.totalSpace`, `pdBundleTotalSpace`, `PLFiberedFiltration` |
| `PolyhedralSubdivision.lean` | §§2.3, 3.2 | `equalValueLocus`, `subdivisionWallSet`, `openIndexCell`, `inducedBundleIndexing_eq_of_isPreconnected`, `bundleBirthDeathPairs_eq_of_isPreconnected`, `closedIndexPolyhedron`, `templateDiagramSet_eq_of_mem_closedIndexPolyhedron` |
| `AppendixTranspositions.lean` | App. A (`lem:multiple_trans`, `sec:step2mods`) | `IsInvertedPair`, `RepresentsInversionSet`, `exists_adjacent_invertedPair`, `exists_adjacent_ordering_of_inversionSet`, `runStep2Queue`, `runStep2Queue_correct` |
| `AppendixLineSegments.lean` | App. A (`def:edge_detection`, `lem:linesegs`, `sec:step1mods`) | `IsTriangleChord.unique_triangle`, `exists_isVertexDetectedAlongEdge_iff`, `swapsAlongChord_iff_isSegmentDetectedInTriangleFor`, `swapsAlongInteriorEdge_iff_xor_detected`, `step1Dict2`, `step1InteriorEdgeLabels`, `representsInversionSet_step1InteriorEdgeQueue` |
| `BundleAlgorithm.lean` | §§3.1, 3.1.1–3.1.3 | `IsVertexGeneric`, `simplexEqualValueLocus_of_isVertexGeneric`, `HasDisjointChordEndpoints`, `hasDisjointChordEndpoints_unique_pair`, `edgeRestriction_crossing_eq_edgeZeroPoint`, `stepCellSingleSwap_valid`, `stepCellMultiSwap_valid`, `runDualWalk_valid`, `mergedRegion_templateDiagramSet_eq`, `queryPDBundle_correct`, `exists_generic_pdBundle_witness`, `exists_interiorEdge_multiSwap_witness` |
