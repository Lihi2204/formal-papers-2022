# A Convex Set with a Rich Difference (`arXiv:2208.03258`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Oliver Roche-Newton and Audie Warren, *"A convex set with a rich difference"* (`arXiv:2208.03258`, submitted 2022-08-05).

## Source & Attribution

- **Title**: *A convex set with a rich difference*
- **Author(s)**: Oliver Roche-Newton, Audie Warren
- **Copyright**: Copyright © 2022 Oliver Roche-Newton, Audie Warren (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.03258 (`arXiv:2208.03258v2`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, theorems, claims, remarks, and asymptotic bounds in `arXiv:2208.03258` are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- An uncompiled draft proof enclosed in `\begin{comment}...\end{comment}` in `main.tex` is excluded from the paper text, while its compiled statement $r_{A+A}(C) \ll |A|^{2/3}$ is formalized and proved via a Szemerédi–Trotter incidence bound for $1$-intersecting families of continuous curves (`ContinuousMap.pointCurveIncidences_le_szemerediTrotter`).
- Historical background results cited in the introduction from external literature—Schoen–Shkredov's bound $|A - A| \gg |A|^{8/5 - o(1)}$, Konyagin/Garaev's energy bound $E(A) \ll |A|^{5/2}$, and Schoen's earlier $n/4$ construction—are external context rather than claims proved in this note; every implication and construction proved in the paper itself is formalized in full.

## Module Structure & Source Correspondence

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Umbrella re-export | `Papers/arxiv_2208_03258.lean` | Re-exports all four paper modules |
| Introduction (convex sets, $E(A)$, Cauchy–Schwarz implications) | `Papers/arxiv_2208_03258/Defs.lean` | `exists_strictConvexOn_strictMono_of_isAddConvex`, `sum_addDiffCount_eq_sq`, `sum_sq_addDiffCount_eq_addEnergy`, `addEnergy_le_of_addDiffCount_le`, `card_sub_ge_of_addDiffCount_le` |
| *The construction* (Theorem 1 & integer remark) | `Papers/arxiv_2208_03258/Construction.lean` | `constructionSeq`, `constructionSet`, `isAddConvex_constructionSet`, `addDiffCount_constructionSet_ge`, `exists_isAddConvex_card_two_mul_and_addDiffCount_ge`, `intConstructionSeq`, `intConstructionSet`, `exists_isAddConvex_int_card_two_mul_and_addDiffCount_ge` |
| *A matching upper bound for the representation function* (Claim & Theorem 2) | `Papers/arxiv_2208_03258/UpperBound.lean` | `gap_strictMono_left`, `gap_strictMono_right`, `claim_gap_index_step`, `addDiffCount_le_card_div_two_of_ne_zero`, `addDiffCount_real_le_card_div_two_of_ne_zero`, `addDiffCount_real_eq_card_at_zero` |
| *Concluding remarks* (sumset bound, $t$-rich difference bounds & optimality) | `Papers/arxiv_2208_03258/ConcludingRemarks.lean` | `addSumCount_le_const_mul_card_rpow`, `exists_const_addSumCount_le`, `card_filter_addDiffCount_ge_le`, `card_filter_addDiffCount_ge_real_le`, `exists_isAddConvex_card_rich_diffs_ge`, `exists_isAddConvex_card_nonzero_rich_diffs_ge`, `optimal_rich_difference_representation` |
| $1$-intersecting continuous curve Szemerédi–Trotter theorem | `PaperLib/Combinatorics/PlanarIncidence/CurveIncidence.lean` | `ContinuousMap.pointCurveIncidences`, `ContinuousMap.pointCurveIncidences_le_szemerediTrotter`, `StrictConvexOn.subsingleton_eq_translate`, `StrictConvexOn.subsingleton_add_orderIso_symm_eq` |
| Surjective order-isomorphism convex representations & incidence bounds | `PaperLib/Combinatorics/Additive/ConvexRepresentation.lean` | `Finset.IsAddConvex.exists_strictConvexOn_orderIso`, `Finset.IsAddConvex.addSumCount_le`, `Finset.IsAddConvex.card_filter_addDiffCount_ge_le` |
