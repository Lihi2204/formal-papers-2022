# Representations of Domains via CF-approximation Spaces

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Representations of Domains via CF-approximation Spaces** by Guojun Wu and
Luoshan Xu (`arXiv:2211.17099v2` / `arXiv:2211.17099`).

## Source & Attribution

- **Title**: *Representations of Domains via CF-approximation Spaces*
- **Author(s)**: Guojun Wu, Luoshan Xu
- **Copyright**: Copyright © 2022 Guojun Wu, Luoshan Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.17099 (`arXiv:2211.17099v2` / `arXiv:2211.17099`); DOI: https://doi.org/10.46298/entics.10420; Electronic Notes in Theoretical Informatics and Computer Science, Volume 2 - Proceedings of ISDT 9 (March 21, 2023) entics:10420
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, remark, example, lemma, proposition, corollary, and theorem in Sections 2–5 of
`arXiv:2211.17099v2` — including the closing categorical equivalence between topological
CF-approximation spaces and algebraic domains — is formalized and proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`s.

## Module Guide

All declarations live in `namespace Papers.arxiv_2211_17099` and are re-exported by
`Papers/arxiv_2211_17099.lean`:

| Paper section | Lean module | Main results formalized |
|:--- |:--- |:--- |
| Section 2: *Preliminaries* (lines 140–209) | `Papers/arxiv_2211_17099/DomainPosets.lean` | Poset and domain classes (`IsConsistent`, `IsCusl`, `IsBcPoset`, `IsContinuousDomain`, `IsAlgebraicDomain`, `IsArithmeticSemilattice`), way-below properties and interpolation (`wayBelow_le`, `exists_wayBelow_between`), and domain bases (`IsDomainBasis`, `isDomainBasis_iff_orderIsDomainBasis`, `isContinuousPreorder_iff_exists_isDomainBasis`, `isAlgebraicPreorder_iff_isDomainBasis_compactElements`). |
| Section 2: *Preliminaries* (lines 210–252) | `Papers/arxiv_2211_17099/AbstractBases.lean` | Fully transitive relations (`IsFullyTransitive`), abstract bases (`AbstractBasis`), round ideals (`IsRoundIdeal`, `RoundIdeal`), and canonical order isomorphisms (`IsDomainBasis.roundIdealOrderIso`, `roundIdealWayBelowOrderIso`). |
| Section 2: *Preliminaries* (lines 267–373) | `Papers/arxiv_2211_17099/ApproximationSpaces.lean` | Generalized approximation spaces (`GASpace`), lower/upper approximation operators (`gaLowerApprox`, `gaUpperApprox`, `reflexive_iff_subset_gaUpperApprox`, `transitive_iff_gaUpperApprox_idem_subset`), `R`-open/`R`-closed sets, topological GA-spaces (`IsTopologicalGASpace`), and the Alexandrov topology induced by a binary relation (`relTopology`, `alexandrovDiscrete_relTopology`). |
| Section 3: *CF-approximation Spaces and CF-closed Sets* | `Papers/arxiv_2211_17099/CFApproxSpace.lean` | CF-approximation spaces (`CFApproxSpace`), CF-closed sets (`IsCFClosed`, `CFClosed`), comparison with abstract bases and the separating example on `ℕ` (`example35CFApproxSpace`, `not_isFullyTransitive_example35Rel`), four-way characterization of CF-closed sets (`isCFClosed_tfae`), way-below characterization (`CFClosed.wayBelow_iff`), continuity of `(CFClosed S, ⊆)` (`CFClosed.isContinuousDomain`), canonical space `(L, ≪, ℱ_L)` (`domainCFApproxSpace`), and the Representation Theorem (`domainOrderIsoCFClosed`, `isContinuousDomain_iff_exists_cfApproxSpace`). |
| Section 4: *Representations of some special domains* | `Papers/arxiv_2211_17099/SpecialDomains.lean` | Basis-to-domain transfer for six special domain classes (`isContinuousSemilattice_of_isDomainBasis`, `isContinuousSupSemilattice_of_isDomainBasis`, `hasBotElem_of_isDomainBasis`, `hasTopElem_of_isDomainBasis`, `isContinuousLattice_of_isDomainBasis`, `isBcDomain_of_isDomainBasis`), corresponding CF-approximation representations, topological CF-approximation spaces (`TopCFApproxSpace`), compact-element characterization (`TopCFApproxSpace.isCompactElement_cfClosed_iff`), and representations of algebraic domains (`isAlgebraicDomain_iff_exists_topCFApproxSpace`) and arithmetic semilattices (`isArithmeticSemilattice_iff_exists_topCFApproxSpace`). |
| Section 5: *CF-approximable Relations and Equivalence of Categories* | `Papers/arxiv_2211_17099/Categories.lean` | CF-approximable relations (`IsCFApproximableRel`, `CFApproximableRel`), four-way interpolation equivalence (`CFApproximableRel.rel_tfae`), induced Scott continuous maps (`CFApproximableRel.inducedMap`, `CFApproximableRel.scottContinuous_inducedMap`), mutual inverse bijection with Scott continuous maps (`CFApproximableRel.ofScottContinuous`, `cfApproximableRelEquivScottContinuous`), categories `CFGA`, `CDOM`, `TopCFGA`, and `ADOM`, and categorical equivalences (`cfgaEquivalenceCDOM : CFGA.{u} ≌ CDOM.{u}`, `topCFGAEquivalenceADOM : TopCFGA.{u} ≌ ADOM.{u}`). |
