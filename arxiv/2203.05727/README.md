# Tracking Dynamical Features via Continuation and Persistence (`arXiv:2203.05727v1`)

Formalization in Lean 4 (`v4.36.0`) of *Tracking Dynamical Features via Continuation and Persistence* by Tamal K. Dey, Michał Lipiński, Marian Mrozek, and Ryan Slechta (`arXiv:2203.05727v1`).

## Source & Attribution

- **Title**: *Tracking Dynamical Features via Continuation and Persistence*
- **Author(s)**: Tamal K. Dey, Michał Lipiński, Marian Mrozek, Ryan Slechta
- **Copyright**: Copyright © 2022 Tamal K. Dey, Michał Lipiński, Marian Mrozek, Ryan Slechta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.05727 (`arXiv:2203.05727v1`); arXiv math.AT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, lemmas, and theorems across Sections 2–5 of `arXiv:2203.05727v1` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms:

- **Section 2 (Combinatorial Dynamical Systems)**: finite abstract simplicial complexes (`AbstractSimplicialComplex`), simplicial closure $\mathrm{cl}_K(A)$ and mouth $\mathrm{mo}_K(A)$, relative ordered simplicial homology $H_k(P, E; \mathbb{F})$ over an arbitrary field $\mathbb{F}$, face-convexity, combinatorial multivector fields $\mathcal{V}$, $\mathcal{V}$-compatibility, multivalued dynamics $F_{\mathcal{V}}(\sigma) = \mathrm{cl}(\sigma) \cup [\sigma]_{\mathcal{V}}$, finite paths and bi-infinite solutions, critical multivectors, essential solutions (Definition 1), invariant parts $\mathrm{Inv}_{\mathcal{V}}(A)$, isolating sets and isolated invariant sets (Definition 2), and the equivalence between isolation and convexity plus $\mathcal{V}$-compatibility (`prop:isolated_equiv_convex_vcomp`).
- **Section 3 (Tracking Isolated Invariant Sets)**: isolation of $\mathrm{Inv}_{\mathcal{V}}(A)$ for convex $\mathcal{V}$-compatible sets (`prop:invariant_part_of_convex_vcomp`), the convex $\mathcal{V}$-compatible hull $\langle X \rangle_{\mathcal{V}}$, atomic refinements and atomic coarsenings, the Tracking Protocol (Steps 1(a–e) and 2(f–g)), and connectivity of any two multivector fields on a finite simplicial complex by a sequence of atomic rearrangements.
- **Section 4 (Tracking via Continuation)**: index pairs (`def:index_pair`), Conley index $H_k(P, E; \mathbb{F})$, minimal index pair $(\mathrm{cl}(S), \mathrm{mo}(S))$ (`prop:closure-mouth`, `prop:P_minus_E_convex_vcomp`, `prop:convex-and-v-compatible-gives-index-pair`), connecting sequences of index pairs and continuation, soundness and necessity of Step 1 of the Tracking Protocol (`thm:refinement-case`, `thm:coarsening-case-1-2`, `thm:impossible_continuation`), inclusion trichotomy (`prop:isolated-invariant-set-inclusion`, `thm:subset-thm`), and inclusion-minimality of the tracked isolated invariant set (`prop:min-perturbation`).
- **Section 5 (Tracking via Persistence)**: index pairs in an isolating set $N$ (`def:index_pair_in_N`), push-forward $\mathrm{pf}_{\mathcal{V}}(A, N)$ and its index-pair property (`thm:push_forward_is_index_pair`), intermediate multivector fields $\mathcal{V}_1 \overline{\cap} \mathcal{V}_2$ and intersections of index pairs (`thm:intersecting_index_pairs`, `prop:p_isolates`, `prop:index_pair_in_p`, `thm:index_pairs_for_same_invariant_set`), acyclicity and Conley index isomorphisms under index-pair inclusions (`lem:semi-equal_isomorphism`, `thm:inclusion-induces-isomorphism`), zigzag filtrations and their realization as representations of `TauCeti.OrientedPathQuiver`, Krull–Schmidt uniqueness of full-length continuation barcodes (`thm:continuation-barcode`), adjacent isolated invariant sets, generalized continuation zigzag filtrations, and minimality for Step 2(f).

## Module Structure

| Source Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sections 2, 4.1, 5.2 | `Papers/arxiv_2203_05727/RelativeHomology.lean` | `closure`, `mouth`, `IsClosedSet`, `IsConvex`, `relativeChainComplex`, `RelativeHomology`, `relativeHomologyMap`, `isIso_relativeHomologyMap_excision`, `isIso_relativeHomologyMap_of_right_acyclic`, `isIso_relativeHomologyMap_of_left_acyclic` |
| Section 2 | `Papers/arxiv_2203_05727/CombinatorialDynamics.lean` | `MultivectorField`, `multivectorOf`, `IsVCompatible`, `mvMap`, `mvMapSet`, `IsPath`, `IsSolution`, `IsCritical`, `IsEssentialSolution`, `invPart`, `IsIsolatingSet`, `IsIsolatedInvariantSet`, `IsInvariantSet.isIsolatedInvariantSet_iff_isConvex_and_isVCompatible` |
| Section 3 | `Papers/arxiv_2203_05727/TrackingProtocol.lean` | `isIsolatingSet_closure_invPart`, `invariantPart_isIsolatedInvariantSet_of_isConvex_isVCompatible`, `convexVCompatibleHull`, `IsAtomicRefinement`, `IsAtomicCoarsening`, `IsAtomicRearrangement`, `trackingProtocolStep`, `trackingProtocolStep_targetSet_isIsolatedInvariantSet`, `exists_atomicRearrangement_chain` |
| Section 4 | `Papers/arxiv_2203_05727/Continuation.lean` | `IsIndexPair`, `ConleyIndex`, `isIndexPair_closure_mouth_of_isConvex_isVCompatible`, `isIndexPair_closure_mouth`, `isConvex_and_isVCompatible_sdiff_of_isIndexPair`, `IsConnectingIndexPairSeq`, `Continues`, `isIndexPair_closure_mouth_of_isAtomicRefinement`, `isIndexPair_closure_mouth_of_isAtomicCoarsening`, `no_common_indexPair_of_coarsenBetween_ne`, `trackingProtocolStep_continuation_iff_exists_common_indexPair`, `subset_or_superset_of_trackingProtocolStep_continuation`, `trackingProtocolStep_continuation_minimal` |
| Sections 5.1–5.2 | `Papers/arxiv_2203_05727/PushForward.lean` | `IsIndexPairIn`, `IsIndexPairIn.toIsIndexPair`, `pushForward`, `isIndexPairIn_pushForward`, `interMultivectorField`, `IsIndexPairIn.inter`, `IsIndexPair.isIsolatingSet_P`, `IsIndexPair.toIsIndexPairIn_self`, `IsIndexPairIn.inter_same` |
| Section 5.2 (Homology Invariance) | `Papers/arxiv_2203_05727/HomologyInvariance.lean` | `isIso_relativeHomologyMap_of_semiEqual`, `isIso_relativeHomologyMap_of_indexPair_subset`, `conleyIndex_iso_of_indexPair` |
| Section 5.2 (Zigzag Filtrations) | `Papers/arxiv_2203_05727/ZigzagFiltration.lean` | `ZigzagFiltration`, `indexPairZigzagFiltration`, `continuationZigzagFiltration`, `ZigzagFiltration.persistenceModule`, `ZigzagFiltration.AllStepsIsIso`, `continuationZigzagFiltration_allStepsIsIso` |
| Sections 5.2–5.4 | `Papers/arxiv_2203_05727/Persistence.lean` | `continuation_barcode_unique`, `continuationZigzagFiltration_barcode_unique`, `AreAdjacent`, `generalContinuationZigzagFiltration`, `persistenceStep_minimal`, `naiveIntersectionZigzagFiltration` |
| Sections 2–4 (Examples) | `Papers/arxiv_2203_05727/Examples.lean` | `twoEdgeComplex`, `gradientMultivectorField`, `refinedMultivectorField`, `isCritical_mv₀`, `nonvacuity_tracking_witness` |
| Umbrella | `Papers/arxiv_2203_05727.lean` | Re-exports all modules above |
