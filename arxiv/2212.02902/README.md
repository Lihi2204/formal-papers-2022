# Formalization of *A Univalent Formalization of Constructive Affine Schemes*

## Source & Attribution

- **Title**: *A Univalent Formalization of Constructive Affine Schemes*
- **Author(s)**: Max Zeuner, Anders Mörtberg
- **Copyright**: Copyright © 2022 Max Zeuner, Anders Mörtberg (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.02902 (`arXiv:2212.02902`); DOI: https://doi.org/10.4230/LIPIcs.TYPES.2022.14; 28th International Conference on Types for Proofs and Programs (TYPES 2022), LIPIcs, volume 269
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, lemmas, propositions, theorems, and corollaries of
Sections 3–5 of `arXiv:2212.02902` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), stated inside `namespace Papers.arxiv_2212_02902` on shared `Mathlib` and
`PaperLib` carriers:

- Canonical `Mathlib` carriers: `Localization`, `Localization.Away`, `IsLocalization`,
  `CommRingCat`, `CategoryTheory.Under (CommRingCat.of R)`, and `CategoryTheory.Functor.pointwiseRightKanExtension`.
- Reusable `PaperLib` carriers: `RingTheory.ZariskiLattice` and `RingTheory.ZariskiSupport`
  (`PaperLib.RingTheory.Spectrum.ZariskiLattice.{Basic,Universal}`), and
  `Order.SheafDiagOb`, `Order.SheafDiagHom`, `Order.IsLatticeBasis`, `Order.IsLatticeSheaf`,
  `Order.IsBasisSheaf`, and `Order.basisRan` (`PaperLib.Order.Lattice.LatticeSheaf`).

### Lean 4 Type-Theoretic Setting vs. Cubical Agda

The source paper develops constructive affine schemes in Cubical Agda using higher-inductive
propositional truncations (`‖X‖`), set quotients, univalence, and the Structure Identity
Principle (SIP) to promote ring and $R$-algebra isomorphisms to paths. In Lean 4's classical type
theory under standard Lean axioms (without univalence), propositional truncation is represented by
proof-irrelevant `Nonempty` (with `Classical.choice` for representative selection), paths in
commutative rings and $R$-algebras correspond to canonical isomorphisms (`≃+*`, `≃ₐ[R]`, and
isomorphisms in `CommRingCat` and `CategoryTheory.Under (CommRingCat.of R)`), and dependent `PathP` transport across
localization squares in `mainThm` is formalized via general cone isomorphism transfer in
`CategoryTheory.Under (CommRingCat.of R)` using subsingleton hom-types between localizations. Section 6 ("Conclusion")
consists of historical remarks, comparison discussion, and future directions without new theorems.

## Section-to-Module Map

| Source section | Lean module | Main results |
|:--- |:--- |:--- |
| Section 3.1 (`algebra.tex`, Localizations) | `Papers/arxiv_2212_02902/Localizations.lean` | Universal property (`locSubmonoidHomUnique`, `nonempty_hom_unique_of_isUnit`, `nonempty_under_hom_of_isUnit`), `LocChar` (`locCharAlgEquiv`, `locCharRingEquiv`, `locCharUnderIso`, uniqueness), `InvElIds` (`locAwayCompEquiv`, `locAwayOfIsUnitEquiv`, `locAwayBiInvEquiv` and ring/`Under` variants) |
| Section 3.2 (`algebra.tex`, The Zariski lattice) | `Papers/arxiv_2212_02902/ZariskiSpectrum.lean` | `plusplusfact`, `dotdotfact`, `basicOpen_le_tfae`, `basicOpen_eq_iff_unique_under_iso`, `zariskiUniversalEquiv`, `zariskiUniversal_id`, `isLatticeBasis_basicOpenSet`, `int_basicOpen_not_le_two_three` |
| Section 4 (`categorytheory.tex`, Pullback reduction) | `Papers/arxiv_2212_02902/LatticeSheaves.lean` | `PBreduce` (`isLatticeSheaf_iff_terminal_and_isPullback`) |
| Section 4 (`categorytheory.tex`, Right Kan extension) | `Papers/arxiv_2212_02902/KanExtension.lean` | `coverLemma` (`isLimitBasisRanCoverCone`, `basisRanCoverIso`), `lemma1` (`isLatticeSheaf_basisRan`) |
| Section 5 (`structuresheaf.tex`, Universal presheaf & sections) | `Papers/arxiv_2212_02902/UniversalPresheaf.lean` | `recPTtoCommAlgebra`, `universalPShf`, `universalPShfObjIso`, `universalPShf_map_eq_unique`, `structureBasisPresheafUnder`, `structureBasisPresheaf`, `structureSheaf`, `baseSections`, `globalSections` |
| Section 5 (`structuresheaf.tex`, Sheaf proof & witnesses) | `Papers/arxiv_2212_02902/StructureSheaf.lean` | `oneIdealToLimLemma`, `mainThm` (`structureBasisPresheaf_isBasisSheaf`), final corollary (`structureSheaf_isLatticeSheaf`), `ℤ` section and gluing witnesses (`int_glue_two_three`) |
| Entrypoint | `Papers/arxiv_2212_02902.lean` | Public umbrella re-exporting all six modules |
