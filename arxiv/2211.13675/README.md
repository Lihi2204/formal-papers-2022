# On Perfect Bases in Finite Abelian Groups (`arXiv:2211.13675v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On Perfect Bases in Finite Abelian Groups*
- **Author(s)**: Bela Bajnok, Connor Berson, Hoang Anh Just
- **Copyright**: Copyright © 2022 Bela Bajnok, Connor Berson, Hoang Anh Just (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.13675 (`arXiv:2211.13675v1`); arXiv math.NT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, intermediate lemmas, propositions, and theorems in `main.tex` (`arXiv:2211.13675v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2211_13675`.

In the general classification theorems (`Theorem 1`, `Theorem 2`, and `Theorem 3`), the standing non-degeneracy hypothesis `[Nontrivial G]` ($|G| \ge 2$) and positivity condition $0 < s$ are made explicit (for the trivial group $|G| = 1$, the empty subset $A = \emptyset$ is vacuously a perfect (restricted) $s$-basis for every $s \ge 1$).

## Section-to-Module Mapping

| Paper Section (`main.tex`) | Lean Module | Key Declarations (`Papers.arxiv_2211_13675.*`) |
|:--- |:--- |:--- |
| Section 1 (Definitions & group-order formulas, lines 83–116) | `Papers/arxiv_2211_13675/Defs.lean` | `hFoldAddSumset`, `IsAddBasis`, `IsPerfectAddBasis`, `IsAddBasisOfOrder`, `restrictedHFoldAddSumset`, `IsRestrictedAddBasis`, `IsPerfectRestrictedAddBasis`, `IsPerfectAddBasis.card_group_eq`, `IsPerfectRestrictedAddBasis.card_group_eq` |
| Section 1 & Section 2 (Theorems 1 & 2, lines 96–108, 136–180) | `Papers/arxiv_2211_13675/Unrestricted.lean` | `isPerfectAddBasis_classification` (Theorem 1), `exists_isPerfectAddBasis_iff_exists_isAddBasisOfOrder`, `isAddSidonOfOrder_and_isAddBasisOfOrder_classification` (Theorem 2) |
| Section 1 & Section 3 (Elementary abelian $2$-group branch, lines 121–123, 181–193) | `Papers/arxiv_2211_13675/RestrictedElemAbelian.lean` | `IsElemAbelian2Group`, `exists_addEquiv_fin_zmod_two_of_isElemAbelian2Group`, `isPerfectRestrictedAddBasis_zmod_two`, `isPerfectRestrictedAddBasis_zmod_two_prod`, `isPerfectRestrictedAddBasis_fin_four_zmod_two`, `not_exists_isPerfectRestrictedAddBasis_fin_twelve_zmod_two`, `isElemAbelian2Group_exists_isPerfectRestrictedAddBasis_two_iff` |
| Section 3 (Small-order classification, witnesses & $\mathbb{Z}_{11}$ impossibility, lines 231–237) | `Papers/arxiv_2211_13675/RestrictedNonElemAbelianSmall.lean` | `isElemAbelian2Group_of_card_eq_two`, `addEquiv_zmod_four_or_elemAbelian2_of_card_eq_four`, `addEquiv_zmod_of_card_prime`, `classification_card_sixteen`, `isPerfectRestrictedAddBasis_zmod_four`, `isPerfectRestrictedAddBasis_zmod_seven`, `isPerfectRestrictedAddBasis_zmod_two_sq_prod_zmod_four`, `not_exists_isPerfectRestrictedAddBasis_zmod_eleven` |
| Section 3 (Order-16 impossibility in $\mathbb{Z}_{16}$ and $\mathbb{Z}_2 \times \mathbb{Z}_8$, line 237) | `Papers/arxiv_2211_13675/RestrictedNonElemAbelianCard16.lean` | `not_exists_isPerfectRestrictedAddBasis_zmod_sixteen`, `not_exists_isPerfectRestrictedAddBasis_zmod_two_prod_zmod_eight` |
| Section 3 (Order-16 impossibility in $\mathbb{Z}_4 \times \mathbb{Z}_4$, line 237) | `Papers/arxiv_2211_13675/RestrictedNonElemAbelianZ4Sq.lean` | `not_exists_isPerfectRestrictedAddBasis_zmod_four_sq` |
| Section 1 & Section 3 (Non-elementary-abelian $2$-groups & Theorem 3, lines 124–127, 194–238) | `Papers/arxiv_2211_13675/RestrictedNonElemAbelian.lean` | `twoTorsionSubgroup`, `repCount`, `card_union_sub_self_ge`, `not_isElemAbelian2Group_exists_isPerfectRestrictedAddBasis_two_iff`, `exists_isPerfectRestrictedAddBasis_two_iff` (Theorem 3) |
| Section 4 (Propositions 4, 5, and 8, lines 259–310) | `Papers/arxiv_2211_13675/GeneralFamilies.lean` | `exists_isPerfectRestrictedAddBasis_iff_card_eq_two_pow` (Proposition 4), `exists_isPerfectRestrictedAddBasis_zmod_two_pow_sub_one` (Proposition 5), `exists_isPerfectRestrictedAddBasis_elemAbelian2` (Proposition 8) |
| Section 4 (Proposition 9, lines 312–331) | `Papers/arxiv_2211_13675/GeneralFamiliesZ4.lean` | `exists_isPerfectRestrictedAddBasis_elemAbelian2_prod_zmod4` (Proposition 9) |
| Root re-export | `Papers/arxiv_2211_13675.lean` | Publicly re-exports all modules above |
