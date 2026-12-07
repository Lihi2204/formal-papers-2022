# Formalization of "A note on reduction of tiling problems" (`arXiv:2211.07140`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Tom Meyerovitch, Shrey Sanadhya, and Yaar Solomon, *A note on reduction of tiling problems* (`arXiv:2211.07140`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

## Source & Attribution

- **Title**: *A note on reduction of tiling problems*
- **Author(s)**: Tom Meyerovitch, Shrey Sanadhya, Yaar Solomon
- **Copyright**: Copyright © 2022 Tom Meyerovitch, Shrey Sanadhya, Yaar Solomon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.07140 (`arXiv:2211.07140v1`); arXiv math.CO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, corollaries, and proofs in `reduction_paper.tex` (`arXiv:2211.07140`) are formalized inside `namespace Papers.arxiv_2211_07140` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Arbitrary fundamental domains in Theorem 1.1**: The statement `tiling_reduction` holds for any fundamental domain $D$ for $\ker(\pi)$ without requiring $0 \in D$ (while `exists_isFundamentalDomain_zero_mem` also formalizes the paper's proof-time adjustment to a fundamental domain containing $0$).
- **All dimensions $d \in \mathbb{N}$ in Lemma 2.1**: While the paper's Section 2 proof writes out $d \ge 2$ explicitly, `exists_rigidTileSystem` establishes Lemma 2.1 for every $d \in \mathbb{N}$ ($d = 0$, $d = 1$ via 1D bump-and-dent tiles and Frobenius step rigidity, and $d \ge 2$ via centered hypercubes and width-1 frames).
- **Effective & logical decidability (Corollaries 1.3–1.4)**: `manyOneReducible_hasTilingList_of_computable` and `computablePred_hasTilingList_of_computable` formalize many-one reducibility and `ComputablePred` transfer for list-encoded tile tuples over computable surjective quotients $\pi : \mathbb{Z}^d \to+ \Gamma$, specialized to $\mathbb{Z}^{d-m} \times \prod_{i=1}^m \mathbb{Z}/M_i\mathbb{Z}$ in `computablePred_hasTilingList_prod_zmod`; `tiling_reduction_in_model`, `logical_decidability`, and `logical_decidability_of_interprets` formalize Hilbert derivability (`FirstOrder.Language.Theory.Provable`) transfer between `tilingSentenceZ (reducedTilingTuple π hsurj hD F)` and `tilingSentenceG π hsurj hD F` in any first-order theory proving or syntactically interpreting (`Theory.InterpretsVia`) `tilingBaseTheory d π hD`, accompanied by standard 5-sorted model satisfiability (`tilingBaseTheory_isSatisfiable`) and semantic faithfulness (`standardTilingModel_models_tilingSentenceZ_iff`, `standardTilingModel_models_tilingSentenceG_iff`).
- **Topological conjugacy (Corollary 3.1)**: `dynamics_reduction` formalizes the topological conjugacy between $(\mathrm{Tile}(\tilde F_1, \dots, \tilde F_k; \mathbb{Z}^d), \sigma^{(N)})$ and $(\mathrm{Tile}(F_1, \dots, F_k; \Gamma) \times \{1, \dots, N^d\}, \sigma^{(\pi)} \times \mathrm{Id})$ on the compact Cantor product `(Fin k → (Γ → Bool))` and `Fin (N ^ d)`, explicitly recording the paper's tacit nonemptiness assumption `∀ j : Fin k, (F j).Nonempty` used to translate each tile to contain $0$ (with `dynamics_reduction_of_zero_mem` covering the explicit $0 \in F_j$ construction).

## Module Map

- `Papers/arxiv_2211_07140.lean`: umbrella re-export module.
- `Papers/arxiv_2211_07140/Defs.lean`: `IsDirectSum`, `scaleSet`, `scaleTuple`, `scaleSubgroup`, `Tile`, `TileZero`, `IsSubgroupPeriodic`, `IsPeriodicTuple`, `IsAperiodicTuple`, `IsFundamentalDomain`, `piTensor`, `preimageTuple`, and Lemma 2.2 (`IsDirectSum.image_of_surjective_of_periodic`, `pairwiseDisjoint_image_of_surjective_of_periodic`).
- `Papers/arxiv_2211_07140/BoxesAndFrames.lean`: `boxFinset`, `frameFinset`, non-containment of translates between distinct frames (`not_vadd_frameFinset_subset`), fundamental domain property `boxFinset_isFundamentalDomain`, and $\ell^\infty$-connectedness `vadd_frameFinset_subset_or_disjoint`.
- `Papers/arxiv_2211_07140/RigidTileSystem.lean`: `RigidTileSystem`, Remark 2.1(ii) (`RigidTileSystem.perm_mem_tileZero`), `rigidTileSystemZero` ($d = 0$), and 1D master tile `oneDimMasterSet`.
- `Papers/arxiv_2211_07140/JigsawTiles.lean`: `JigsawData` and geometric rigidity for the $d \ge 2$ jigsaw-puzzle construction.
- `Papers/arxiv_2211_07140/OneDimRigidTiles.lean`: 1D split master tile, auxiliary dent-pair tiles `oneDimAuxTile`, Frobenius step invariance, and rigidity characterization in $\mathbb{Z}$.
- `Papers/arxiv_2211_07140/RigidTiles1D.lean`: `rigidTileSystemOne` ($d = 1$ rigid tile system).
- `Papers/arxiv_2211_07140/RigidTiles.lean`: `rigidTileSystemSuccSucc` ($d \ge 2$) and Lemma 2.1 (`exists_rigidTileSystem`).
- `Papers/arxiv_2211_07140/TilingReduction.lean`: `cosetRep`, `cosetLiftFinset`, `reducedTile`, Theorem 1.1 (`tiling_reduction`), and Corollary 1.2 (`exists_isAperiodicTuple_of_surjective`, `exists_isAperiodicTuple_of_fg`, `exists_isAperiodicTuple_prod_zmod`).
- `Papers/arxiv_2211_07140/DecidabilityReduction.lean`: `HasTiling`, `HasTilingList`, `tile_nonempty_iff_reducedTile_nonempty`, `computableSection_isFundamentalDomain`, and Corollary 1.3 (`manyOneReducible_hasTilingList_of_computable_section`, `computablePred_hasTilingList_of_computable_section`, `manyOneReducible_hasTilingList_of_computable`, `computablePred_hasTilingList_of_computable`, `computablePred_hasTilingList_prod_zmod_uniform`, `computablePred_hasTilingList_prod_zmod`).
- `Papers/arxiv_2211_07140/DynamicsReduction.lean`: `toSetTuple`, `TileSpace`, `TileZeroSpace`, `shiftHomeo`, `shiftActionPi`, `shiftAction`, `scaledShiftAction`, `isClosed_tileSpace`, `compactSpace_tileSpace`, `tileSpace_shiftActionPi_invariant`, `restrictTileActionPi`, `restrictTileScaledAction`, `nonnegBoxFinset`, `tileShiftPiece`, and Corollary 3.1 (`dynamics_reduction_of_zero_mem`, `dynamics_reduction`).
- `Papers/arxiv_2211_07140/TilingLogicLanguage.lean`: `TilingFunc`, `TilingRel`, `TilingLang`, term constructors, bounded-formula combinators (`exs`, `exsLoop`), `finTileListSentence`, `tilingSentenceZ`, and `tilingSentenceG`.
- `Papers/arxiv_2211_07140/TilingLogicTheory.lean`: `kerRank`, `kerBasis`, `kerBasis_span`, axiom families (`intRingAxioms`, `intOrderAxioms`, `intIndAxioms`, `zvecAxioms`, `grpAxioms`, `compAxioms`, `kerDomainAxioms`), and `tilingBaseTheory`.
- `Papers/arxiv_2211_07140/TilingLogicIntegers.lean`: `ZRing`, `ZVec`, `Grp`, `InternalZSet`, `InternalGSet`, `zringCommRing`, `zringLinearOrder`, `zringIsStrictOrderedRing`, `zring_discrete`, `zring_euclid`, `zring_ind`, and `realize_intTerm`.
- `Papers/arxiv_2211_07140/TilingLogicModel.lean`: `zvecEquiv`, `zvecAddCommGroup`, `zvecSmul`, `castVec`, `castVec_injective`, and vector term realization lemmas.
- `Papers/arxiv_2211_07140/TilingLogicQuotient.lean`: `grpAddCommGroup`, `piM`, `piM_surjective`, `piM_kerBasis`, `piM_ker_span`, `memDSet`, `memD_isFundamentalDomain`, and `castVec_mem_memDSet`.
- `Papers/arxiv_2211_07140/TilingLogicSentences.lean`: `InternalZSet.comp`, `InternalGSet.comp`, `realize_finTileListSentence_iff`, `realize_tilingSentenceZ_iff`, and `realize_tilingSentenceG_iff`.
- `Papers/arxiv_2211_07140/TilingLogicInternalLift.lean`: `zring_dvd_of_int_mul`, `zring_exists_nat_lt`, `piM_castVec_eq_iff`, `InternalZSet.add_zvecSmul_mem_of_step`, `nsmul_zvec_injective`, `castVec_T_fundamentalDomain`, `castVec_T_isDirectSum`, and `castVec_T_tuple_directSum`.
- `Papers/arxiv_2211_07140/TilingLogicModelHelpers.lean`: `castVec_T_tuple_fundamentalDomain`, `reducedTile_parts_disjointM`, `castVec_reducedTile_eq`, and `reducedTileM_add_of_periodic`.
- `Papers/arxiv_2211_07140/TilingLogicModelReduction.lean`: `tiling_reduction_in_model_of_zero_mem`.
- `Papers/arxiv_2211_07140/LogicalDecidability.lean`: `reducedTilingTuple`, `tiling_reduction_in_model`, Corollary 1.4 (`logical_decidability_of_zero_mem`, `logical_decidability`, `logical_decidability_of_interprets_of_zero_mem`, `logical_decidability_of_interprets`), `StandardTilingModel`, `standardTilingStructure`, `standardTilingModel_models_tilingBaseTheory`, `tilingBaseTheory_isSatisfiable`, `standardTilingModel_models_tilingSentenceZ_iff`, and `standardTilingModel_models_tilingSentenceG_iff`.

## Results Inventory

| Source Item | Lean Declaration(s) |
|:--- |:--- |
| Section 1 definitions & `\eqref{eq:GT_notation_space_of_co-tiles}` | `IsDirectSum`, `scaleSet`, `Tile`, `TileZero`, `IsPeriodicTuple`, `isPeriodicTuple_iff_exists_directSum`, `IsAperiodicTuple`, `IsFundamentalDomain`, `piTensor` |
| Theorem 1.1 (, `\eqref{eq:tiling_reduction1}`) | `reducedTile`, `tiling_reduction` |
| Corollary 1.2 & FG / product specializations | `exists_isAperiodicTuple_of_surjective`, `exists_surjective_from_fin_int_of_fg`, `exists_isAperiodicTuple_of_fg`, `exists_isAperiodicTuple_prod_zmod` |
| Corollary 1.3 | `manyOneReducible_hasTilingList_of_computable_section`, `computablePred_hasTilingList_of_computable_section`, `manyOneReducible_hasTilingList_of_computable`, `computablePred_hasTilingList_of_computable`, `computablePred_hasTilingList_prod_zmod_uniform`, `computablePred_hasTilingList_prod_zmod` |
| Corollary 1.4 | `TilingLang`, `tilingBaseTheory`, `tilingSentenceZ`, `tilingSentenceG`, `reducedTilingTuple`, `tiling_reduction_in_model_of_zero_mem`, `tiling_reduction_in_model`, `logical_decidability_of_zero_mem`, `logical_decidability`, `logical_decidability_of_interprets_of_zero_mem`, `logical_decidability_of_interprets`, `tilingBaseTheory_isSatisfiable`, `standardTilingModel_models_tilingSentenceZ_iff`, `standardTilingModel_models_tilingSentenceG_iff` |
| Lemma 2.1 | `RigidTileSystem`, `exists_rigidTileSystem` |
| Remark 2.1(ii) | `RigidTileSystem.perm_mem_tileZero` |
| Lemma 2.2 | `IsDirectSum.image_of_surjective_of_periodic`, `pairwiseDisjoint_image_of_surjective_of_periodic` |
| Section 3 & Corollary 3.1 | `isClosed_tileSpace`, `compactSpace_tileSpace`, `tileSpace_shiftActionPi_invariant`, `nonnegBoxFinset_isFundamentalDomain`, `tileShiftPiece`, `dynamics_reduction_of_zero_mem`, `dynamics_reduction` |
