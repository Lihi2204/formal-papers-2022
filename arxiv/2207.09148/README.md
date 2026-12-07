# A Characterisation of Orthomodular Spaces by Sasaki Maps (`arXiv:2207.09148v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Bert Lindenhovius and Thomas Vetterlein, *A characterisation of
orthomodular spaces by Sasaki maps* (`arXiv:2207.09148v2`, *Int J Theor Phys* 62, 59 (2023)).

## Formalization Notes

Source: `main.tex` (*A characterisation of orthomodular spaces by
Sasaki maps*, Bert Lindenhovius and Thomas Vetterlein, `arXiv:2207.09148v2`, *Int J Theor Phys* 62,
59 (2023)).

None.

## Source & Attribution

- **Title**: *A characterisation of orthomodular spaces by Sasaki maps*
- **Author(s)**: Bert Lindenhovius, Thomas Vetterlein
- **Copyright**: Copyright © 2022 Bert Lindenhovius, Thomas Vetterlein (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.09148 (`arXiv:2207.09148v2`); DOI: https://doi.org/10.1007/s10773-022-05261-0; *Int J Theor Phys* 62, 59 (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, example, intermediate lemma, proposition, and theorem in compiled Sections 1–5 of
`main.tex` (28 core items and 7 examples) is formalized in `Papers.arxiv_2207_09148`.

## Axioms

All declarations in `Papers.arxiv_2207_09148` depend exclusively on Lean's standard foundational
axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, and
zero megatheorem axioms (`OrthomodularSpace.maeda_maeda_representation` and
`OrthomodularSpace.soler_orthomodular_hilbert` are proved from standard axioms in `PaperLib`).

## Module Structure

All paper-specific declarations live inside `namespace Papers.arxiv_2207_09148` and build directly
on the canonical `PaperLib.Logic.NonClassical.Orthoset`,
`PaperLib.LinearAlgebra.SesquilinearForm.OrthomodularSpace`,
`PaperLib.LinearAlgebra.SesquilinearForm.HilbertForm`, and
`PaperLib.LinearAlgebra.SesquilinearForm.PironSoler` leaf modules.

- [SasakiExamples.lean](Papers/arxiv_2207_09148/SasakiExamples.lean) — **Sections 1–2**:
  - Orthoset rank (`orthoset_rank_char`, `orthoset_rank_eq_iSup_enatCard`), projective orthosets
    `Projective h han` (`projective_orthoset_of_hermitian`), punctured orthoposets `NonZero P`
    (`nonZero_orthoset_of_orthoPoset`), and Vetterlein's correspondence between point-closed
    orthosets and complete atomistic ortholattices (`pointClosed_to_atomistic_correspondence`,
    `atomistic_to_pointClosed_correspondence`).
  - Graph-theoretic irreducibility characterization (`HasNonPerpPath`, `IsNonPerpConnected`,
    `isIrreducible_iff_isNonPerpConnected`), core Sasaki definitions (`NonPerp`, `IsSasakiMap`,
    `IsSasakiSpace`), isomorphism invariance
    (`mapSasakiMap`, `isSasakiSpace_of_orthoEquiv`), projective Sasaki spaces of orthomodular
    spaces (`projSasakiMap`, `projective_isSasakiSpace_of_isOrthomodular`), sufficient Sasaki-map
    criteria (`exists_isSasakiMap_of_sufficient`), complete graphs (`CompleteGraph`,
    `completeGraph_isSasakiSpace`), the 4-cycle `Cycle4` (`cycle4_orthoClosed_classification`,
    `cycle4_not_isPointClosed`, `cycle4_isSasakiSpace`), the two-disjoint-edge graph `TwoEdges4`
    (`twoEdges4_isPointClosed`, `twoEdges4_orthoClosed_classification`, `twoEdges4_isSasakiSpace`),
    Sasaki projection identities (`sasakiProj_facts`), and complete orthomodular lattices on
    `NonZero L` (`orthoLatticeIsoOrthoClosedNonZero`, `completeOML_nonZero_isSasakiSpace`).
- [DaceyLattice.lean](Papers/arxiv_2207_09148/DaceyLattice.lean) — **Sections 3.1–3.6**:
  - Dacey spaces (`IsDaceySpace`, `IsDaceySpace.toCompleteOrthomodularLattice`), `perpClosed`,
    maximal `⊥`-sets (`IsMaxPerpSetIn`, `exists_isMaxPerpSetIn_supset`, `exists_isMaxPerpSetIn`),
    and the `⊥`-set reduction (`maxPerpSet_closure_eq_of_exists_isSasakiMap`,
    `isSasakiSpace_iff_forall_isPerpSet_perpClosed`).
  - The 4-path `Path4` isomorphic to `BenzeneO6` (`path4OrthoClosedIsoBenzeneO6`,
    `path4_not_isDaceySpace`, `path4_not_isSasakiSpace`), Dacey's criterion (`dacey_criterion`), and
    Sasaki-is-Dacey (`sasakiSpace_isDaceySpace`).
  - The 10-element horizontal sum `HorizSumB4B8` of `B_4` and `B_8` and its 5-atom orthoset
    `HorizSumAtoms` (`horizSumB4B8_not_hasCoveringProperty`, `horizSumAtomsIsoAtomOrthoset`,
    `horizSumB4B8IsoOrthoClosed`, `horizSumAtoms_isDaceySpace`, `horizSumAtoms_not_isSasakiSpace`).
- [SasakiLattice.lean](Papers/arxiv_2207_09148/SasakiLattice.lean) — **Sections 3.7–3.13 & Theorem 1.8**:
  - Basic elements (`IsBasic`), Wilce's covering criterion (`wilce_covering_criterion`), point-closed
    Dacey + covering implies Sasaki (`pointClosed_dacey_covering_isSasakiSpace`), join invariance
    (`sasaki_join_closure_singleton`), `IsACLattice` implication (`pointClosed_sasakiSpace_isAC`),
    and the combined equivalence and projection formula
    (`pointClosed_sasaki_iff_dacey_ac_and_proj`).
  - Rank-to-height bounds (`rank_le_height_top`, `four_le_height_top_of_four_le_rank`,
    `four_le_rank_projective_of_orthogonal_fin4`, `four_le_rank_projective_hilbertForm_fin4`),
    subspace projection formula (`span_orthoProj_eq_sup_compl_inf`, `sasakiMap_eq_projSasakiMap`,
    `sasakiMap_apply_submodule_eq`), forward Maeda–Maeda property
    (`orthomodularSpace_closedSubspace_is_complete_irreducible_ac_oml`), Theorem 3.13 lattice
    reduction (`sasakiSpace_rank4_lattice_reduction`, `sasakiSpace_subspace_proj_formula`),
    full bidirectional Theorem 3.12 (`hermitian_space_closedSubspace_char`), Theorem 1.8 /
    Theorem 3.13 (`sasakiSpace_characterizes_orthomodularSpace`), finite-4 Hilbert realizations
    (`hilbertForm_fin4_sasaki_char_realization`), and irreducibility sharpness on
    `CompleteGraph (Fin 4)` (`completeGraph_fin4_irreducibility_sharpness`).
- [SasakiProjections.lean](Papers/arxiv_2207_09148/SasakiProjections.lean) — **Section 4**:
  - Finch's full Sasaki set axioms (`IsSasakiSet`, `IsFullSasakiSet`), Galois connection,
    absorption, lattice reconstruction (`IsFullSasakiSet.toComplOrthomodularLattice`,
    `IsFullSasakiSet.orthomodular`, `IsFullSasakiSet.eq_sasakiProj`), converse
    (`complOrthomodularLattice_isFullSasakiSet_sasakiProj`), and witnesses (`isFullSasakiSet_bool`,
    `isFullSasakiSet_closedSubmodule_fin2`, `not_exists_isFullSasakiSet_benzeneO6`).
  - Closure extension `sasakiClosureMap` (`φ̄_A`), range/singleton/injectivity properties
    (`sasakiClosureMap_properties`, `sasakiClosureMap_singleton_cases`, `sasakiClosureMap_injective`),
    self-adjointness (`sasakiClosureMap_selfAdjoint`), arbitrary join preservation
    (`sasakiClosureMap_preserves_joins`), order characterization (`sasakiClosureMap_determines_order`),
    and realization of Finch's full Sasaki set axioms (`sasakiClosureMap_isFullSasakiSet`,
    `isSasakiSpace_sasakiClosureMap_fullSasakiSet`).
- [ClassicalHilbert.lean](Papers/arxiv_2207_09148/ClassicalHilbert.lean) — **Section 5**:
  - Orthoset transitivity and isomorphism invariance (`isTransitive_iff_spec`), orthogonal linear
    independence (`linearIndependent_of_pairwise_apply_eq_zero`), finite-dimensional closedness and
    orthomodularity (`sup_perpSubmodule_eq_top_of_finiteDimensional`,
    `isClosedSubmodule_of_finiteDimensional`, `isOrthomodular_of_finiteDimensional`,
    `isAnisotropic_pi`, `isOrthomodular_pi`), rank bounds (`rank_projective_lt_top_of_finiteDimensional`,
    `exists_orthogonal_seq_of_infinite_rank`, `rank_projective_eq_top_of_orthogonal_seq`).
  - Mayet's equal-length lemma (`mayet_equalLength_of_orthoEquiv_fix_perp`), infinite equal-length
    orthogonal sequence extraction (`transitive_infinite_rank_equalLength_seq`), semilinear `ℓ²`
    Hilbert transport (`semilinear_hilbert_orthoEquiv` via
    `OrthomodularSpace.projective_orthoEquiv_hilbertForm_of_addEquiv`), Theorem 5.1
    (`soler_orthomodular_classical_hilbert`), Theorem 5.3
    (`transitive_sasakiSpace_characterizes_classical_hilbert`), `ℓ²(ℕ, k)` realizations
    (`hilbertForm_nat_realizes_classical_hilbert_char`, `classical_hilbert_nat_realization`), and
    sign sharpness via `-h_ℝ` (`neg_hilbertForm_nat_witness`, `neg_hilbertForm_nat_sign_sharpness`).
