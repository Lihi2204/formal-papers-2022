# Formalization of *A Univalent Formalization of Constructive Affine Schemes*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A Univalent Formalization of Constructive Affine Schemes*
- **Author(s)**: Max Zeuner, Anders Mörtberg
- **Copyright**: Copyright © 2022 Max Zeuner, Anders Mörtberg (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.02902 (`arXiv:2212.02902v2`); DOI: https://doi.org/10.4230/LIPIcs.TYPES.2022.14; 28th International Conference on Types for Proofs and Programs (TYPES 2022), LIPIcs, volume 269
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

## Section-to-Module Map

| Source section | Lean module | Main results |
|:--- |:--- |:--- |
| Section 3.1 (`algebra.tex`, Localizations) | `Papers/arxiv_2212_02902/Localizations.lean` | Universal property (`locSubmonoidHomUnique`, `nonempty_hom_unique_of_isUnit`, `nonempty_under_hom_of_isUnit`), Lemma 1 `LocChar` (`locCharAlgEquiv`, `locCharRingEquiv`, `locCharUnderIso`, uniqueness), Lemma 2 `InvElIds` (`locAwayCompEquiv`, `locAwayOfIsUnitEquiv`, `locAwayBiInvEquiv` and ring/`Under` variants) |
| Section 3.2 (`algebra.tex`, The Zariski lattice) | `Papers/arxiv_2212_02902/ZariskiSpectrum.lean` | Eq. (4) `plusplusfact`, Eq. (5) `dotdotfact`, `basicOpen_le_tfae`, `basicOpen_eq_iff_unique_under_iso`, `zariskiUniversalEquiv`, `zariskiUniversal_id`, `isLatticeBasis_basicOpenSet`, `int_basicOpen_not_le_two_three` |
| Section 4 (`categorytheory.tex`, Pullback reduction) | `Papers/arxiv_2212_02902/LatticeSheaves.lean` | Lemma 3 `PBreduce` (`isLatticeSheaf_iff_terminal_and_isPullback`) |
| Section 4 (`categorytheory.tex`, Right Kan extension) | `Papers/arxiv_2212_02902/KanExtension.lean` | Lemma 4 `coverLemma` (`isLimitBasisRanCoverCone`, `basisRanCoverIso`), Theorem 1 `lemma1` (`isLatticeSheaf_basisRan`) |
| Section 5 (`structuresheaf.tex`, Universal presheaf & sections) | `Papers/arxiv_2212_02902/UniversalPresheaf.lean` | Lemma 5 `recPTtoCommAlgebra`, Lemma 6 `universalPShf`, `universalPShfObjIso`, `universalPShf_map_eq_unique`, `structureBasisPresheafUnder`, `structureBasisPresheaf`, `structureSheaf`, Proposition 1 `baseSections`, Corollary 1 `globalSections` |
| Section 5 (`structuresheaf.tex`, Sheaf proof & witnesses) | `Papers/arxiv_2212_02902/StructureSheaf.lean` | Lemma 7 `oneIdealToLimLemma`, Theorem 2 `mainThm` (`structureBasisPresheaf_isBasisSheaf`), Corollary 2 (`structureSheaf_isLatticeSheaf`), `ℤ` section and gluing witnesses (`int_glue_two_three`) |

## Formalization Notes

- **Lean 4 Type-Theoretic Setting vs. Cubical Agda**: The source paper develops constructive
  affine schemes in Cubical Agda using higher-inductive propositional truncations (`‖X‖`), set
  quotients, Voevodsky univalence, and the Structure Identity Principle (SIP) to promote ring and
  $R$-algebra isomorphisms to paths. Because Lean 4 has proof-irrelevant `Prop` (incompatible with
  univalence) and standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), the
  following faithful adaptations are used:
  - **Univalent descent (`structuresheaf.tex`, Lemma 5 `recPTtoCommAlgebra` and Lemma 6
    `universalPShf`)**: In `Papers/arxiv_2212_02902/UniversalPresheaf.lean`, propositional truncation
    is represented by `Nonempty`, and eliminating into `Under (CommRingCat.of R)` uses
    `Classical.choice` (`recPTtoCommAlgebraObj`) equipped with coherent canonical `Under
    (CommRingCat.of R)` isomorphisms (`recPTtoCommAlgebraIso`, `recPTtoCommAlgebraIso_trans`,
    `universalPShfObjIso`, `universalPShf_map_eq_unique`) and universal uniqueness
    (`recPTtoCommAlgebra`) rather than Kraus's Prop. 2.3 + SIP definitional equality
    `‖F‖(|x|) = F(x)`.
  - **Ring and $R$-algebra equality paths (`algebra.tex`, Lemma 1 `LocChar` and Lemma 2
    `InvElIds`; `structuresheaf.tex`, Proposition 1 `baseSections` and Corollary 1
    `globalSections`)**: Univalent paths between commutative rings and $R$-algebras are formalized
    in `Papers/arxiv_2212_02902/Localizations.lean` and
    `Papers/arxiv_2212_02902/UniversalPresheaf.lean` as canonical equivalences and categorical
    isomorphisms (`≃ₐ[R]`, `≃+*`, `CommRingCat` `≅`, and `Under (CommRingCat.of R)` `≅`), with
    uniqueness for `LocChar` recorded in `locCharAlgEquiv_unique` and `locCharUnderIso_unique`.
  - **Dependent path transport (`structuresheaf.tex`, Theorem 2 `mainThm`)**: Dependent `PathP`
    transport across localization squares in `Papers/arxiv_2212_02902/StructureSheaf.lean` is
    formalized via general cone-isomorphism transfer (`isLimitOfUnderConeIso`) in
    `Under (CommRingCat.of R)` using subsingleton hom-types between localizations, proved uniformly
    for arbitrary finite covers `Fin n`.
- **Scope**: Section 6 ("Conclusion") consists of historical remarks, comparison discussion, and
  future directions without new theorems.
