# Formalization of *On the structure and classification of Bernstein algebras*

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of G. Militaru, *On the structure and classification of Bernstein algebras* (`arXiv:2203.13627v3`).

## Source & Attribution

- **Title**: *On the structure and classification of Bernstein algebras*
- **Author(s)**: G. Militaru
- **Copyright**: Copyright © 2024 G. Militaru (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.13627 (`arXiv:2203.13627v3`); DOI: https://doi.org/10.1142/s0219498825501774; Journal of Algebra and Its Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, propositions, lemmas, theorems, corollaries, remarks, and examples from Sections 1 and 2 of `main.tex` (`arXiv:2203.13627v3`), over an arbitrary field `k` of characteristic ≠ 2 (with `[Infinite k]` wherever the paper's standing assumptions use polynomial-identity arguments, such as Proposition 2.3 and the structure and classification theorems; weight uniqueness holds over any field `k`).

Foundational baric and Bernstein algebra definitions, weight uniqueness, and existence of idempotents of weight `1` are provided in the reusable module `PaperLib.Algebra.NonAssociative.BernsteinAlgebra`.

## Formalization Notes

None.

## Module Map

| Module | Paper Coverage | Key Declarations |
| --- | --- | --- |
| `PaperLib.Algebra.NonAssociative.BernsteinAlgebra` | Section 1 (Preliminaries) | `NonAssocRing.IsFourAlgebra`, `NonAssocRing.IsBernsteinWeight`, `NonAssocRing.IsNormalBernsteinWeight`, `NonAssocRing.IsBernsteinWeight.eq_of_isBernsteinWeight`, `NonAssocRing.IsBernsteinWeight.exists_idempotent_weight_one`, `NonAssocRing.BaricHom`, `NonAssocRing.BaricEquiv`, `NonAssocRing.BaricAut` |
| `Papers.arxiv_2203_13627.Defs` | Section 1 eq. (1), Def 2.1, Remarks 2.2, eqs. (6)/(8), Ex 2.4 | `AffineSemidirect`, `IsBernsteinOperator`, `IsNormalBernsteinOperator`, `bernsteinOperators`, `normalBernsteinOperators`, `isBernsteinOperator_iff_linearized`, `SemidirectBernstein`, `ZeroAlg`, `TrivialBernstein`, `ConstantBernstein`, `UnitBernstein` |
| `Papers.arxiv_2203_13627.Structure` | Prop 2.3, Ex 2.4, Lemma 2.5, Thm 2.6, Thm 2.7 | `isBernsteinWeight_weightProj_iff`, `isNormalBernsteinWeight_weightProj_iff`, `isBernsteinWeight_of_baricEquiv`, `structure_bernstein`, `structure_normalBernstein`, `baricHomEquivCompatiblePair`, `baricEquivEquivCompatibleEquiv` |
| `Papers.arxiv_2203_13627.Classification` | Cor 2.8, Ex 2.9, Def 2.10, Thm 2.11, Rem 2.12 | `bernsteinAutSubgroup`, `bernsteinAutEquiv`, `trivialBernsteinAutEquiv`, `constantBernsteinAutEquiv`, `unitBernsteinAutEquiv`, `BernsteinOpEquiv`, `classifyingEquiv`, `normalClassifyingEquiv`, `fiberClassifyingEquiv` |
| `Papers.arxiv_2203_13627.ExamplesAbelian` | Ex 2.13, Rem 2.16 | `bernsteinOpEquiv_zeroAlg_iff`, `trivialBernstein_baricEquiv_iff_similar`, `bernsteinOpQuotientZeroAlgEquivFin`, `abelianRep_mul_table`, `abelianRepAutEquiv`, `exists_unique_baricEquiv_abelianKer`, `bernsteinTypesWithAbelianKerEquivFin`, `bernstein_dim_two_classification`, `dimTwoA1_not_baricEquiv_dimTwoA2`, `bernsteinTypesDimThreeAbelianEquivFinThree`, `DimTwoFourAlg1`, `DimTwoFourAlg2`, `dim_two_fourAlg_classification` |
| `Papers.arxiv_2203_13627.ExampleDimThree` | Ex 2.14 (operators, algebra automorphisms, classification) | `ExDimThreeAlg`, `omega1`, `omega2`, `omega3`, `mem_bernsteinOperators_exDimThree_iff`, `exDimThreeAlgAutEquivMatrix`, `bernsteinOpQuotientExDimThreeEquivFinThree`, `bernsteinTypesExDimThreeEquivFinThree`, `exists_unique_baricEquiv_exDimThree` |
| `Papers.arxiv_2203_13627.ExampleDimThreeAut` | Ex 2.14 (baric automorphism groups) | `ExDimThreeAut1`, `ExDimThreeAut3`, `baricAutOmega1Equiv`, `baricAutOmega2EquivAlgAut`, `baricAutOmega2Equiv`, `baricAutOmega3Equiv` |
| `Papers.arxiv_2203_13627.ExampleDimThreePeirce` | Rem 2.15 (Peirce subspaces and types) | `peirceU`, `peirceV`, `peirceU_subset_baricKer`, `peirceV_subset_baricKer`, `rank_semidirect_exDimThree`, `peirceU_semidirect_omega1`, `peirceV_semidirect_omega1`, `peirceType_semidirect_omega1`, `peirceU_semidirect_omega2`, `peirceV_semidirect_omega2`, `peirceType_semidirect_omega2` |
| `Papers.arxiv_2203_13627` | Top-level export | Re-exports all seven paper modules |
