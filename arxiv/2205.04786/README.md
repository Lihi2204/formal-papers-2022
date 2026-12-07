# Formalization of *Large subsets of Euclidean space avoiding infinite arithmetic progressions* (`arXiv:2205.04786`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Large subsets of Euclidean space avoiding infinite arithmetic progressions*
- **Authors**: Laurestine Bradford, Hannah Kohut, and Yuveshen Mooroogen
- **Source**: https://arxiv.org/abs/2205.04786 (`arXiv:2205.04786v2`, submitted 2022-05-10, updated 2023-04-20, source dated April 19, 2023; published in *Proceedings of the American Mathematical Society*, 2023-04-28, DOI: https://doi.org/10.1090/proc/16404)
- **Copyright**: Copyright © 2023 Laurestine Bradford, Hannah Kohut, and Yuveshen Mooroogen (retained under the source license).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source work is provided "as-is" without warranties of any kind, as set forth in Section 5 of CC BY 4.0.
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2205_04786/` and `Papers/arxiv_2205_04786.lean`, together with `README.md`, are an AI-generated formalization adapted from the source preprint. No endorsement by, or affiliation with, the original authors or publisher is implied.

## Scope & Mathematical Overview

All definitions, constructions, lemmas, propositions, theorems, and corollaries proved in Sections 1–4 of the paper — together with Chlebík's uniform local finiteness theorem, proved directly via a Tonelli/counting argument — are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom or external axioms.

Companion results from subsequent preprints by Kolountzakis and Papageorgiou and by Burgin, Goldberg, Keleti, MacMahon, and Wang ( and the closing remark of Section 4), which the source quotes without proof as literature context, are not formalized here.

## Section-to-Module Mapping

| Paper section | Lean module | Main declarations (in `Papers.arxiv_2205_04786`) |
| :--- | :--- | :--- |
| Section 1 (Introduction: definitions of arithmetic progressions, unit intervals/cubes, $\bigcup_{n \in \mathbb{N}} [n^2, n^2 + 1]$) | `Papers.arxiv_2205_04786.Defs` | `infArithProg`, `twoSidedArithProg`, `ContainsInfArithProg`, `ContainsPosGapArithProg`, `ContainsIrrationalGapArithProg`, `IsUnitInterval`, `IsAxisUnitCube`, `IsUniformlyLocallyFiniteReal`, `subintervalQ`, `deletedUnitInterval`, `blockEnd`, `blockIndex`, `avoidPiece`, `avoidSet`, `sqIntervalUnion` |
| Sections 1 & 2.1 (Bounded sets, $\bigcup_{n \in \mathbb{N}} [n^2, n^2 + 1]$, and unit-interval measure $1 - 1/N$ of $S = S(N)$) | `Papers.arxiv_2205_04786.Construction` | `not_containsInfArithProg_of_isBounded`, `measurableSet_sqIntervalUnion`, `volume_sqIntervalUnion`, `not_containsInfArithProg_sqIntervalUnion`, `isUnitInterval_iff_ordConnected_volume`, `isAxisUnitCube_iff_ordConnected_volume`, `measurableSet_avoidSet`, `volume_avoidSet_inter_Icc` |
| Sections 2.2–2.3 & Theorem 1.1 (: rational and irrational gap avoidance via Weyl equidistribution) | `Papers.arxiv_2205_04786.Avoidance` | `avoidSet_not_infArithProg_int_pos`, `avoidSet_not_infArithProg_int`, `avoidSet_not_infArithProg_rat`, `avoidSet_not_infArithProg_irrational_pos`, `avoidSet_not_infArithProg_irrational`, `not_containsInfArithProg_avoidSet`, `exists_avoidSet_mainResult`, `exists_avoidSet_posGap_mainResult`, `exists_avoidSet_mainResult_witness` |
| Section 3 (, referee's irrational-gap reduction, and higher-dimensional cubes in $\mathbb{R}^n$) | `Papers.arxiv_2205_04786.RepkaAndHigherDim` | `volume_avoidSet_inter_unitInterval_ge`, `exists_unitInterval_avoid_infArithProg`, `exists_unitInterval_avoid_of_irrational_avoid`, `exists_unitInterval_avoid_of_irrational_avoid_measurable`, `not_containsInfArithProg_prod`, `not_containsInfArithProg_euclideanPi_family`, `not_containsInfArithProg_euclideanPi`, `exists_axisUnitCube_avoid_infArithProg` |
| Section 4 (, , and optimality at $\lambda = 1$) | `Papers.arxiv_2205_04786.Optimality` | `isUniformlyLocallyFiniteReal_iff`, `IsUniformlyLocallyFiniteReal.countable`, `chlebik_theorem`, `exists_twoSidedArithProg_of_volume_compl_lt_top`, `exists_twoSidedArithProg_subset_of_volume_compl_lt_top`, `exists_twoSidedArithProg_of_volume_compl_lt_top_of_chlebik`, `volume_compl_eq_zero_of_full_measure_unit_intervals`, `exists_twoSidedArithProg_of_full_measure_unit_intervals`, `not_exists_unitInterval_avoid_at_one` |
| Paper umbrella | `Papers.arxiv_2205_04786` | Re-exports all paper modules |

## Formalization Notes

- **Positive and negative gaps**: While Theorem 1.1 states avoidance for positive gaps $\Delta > 0$ (noting in Section 1 that symmetrical arguments apply to negative gaps), the block symmetry $S_{-m} = \tau_{2m}(S_{|m|})$ makes `avoidSet N` avoid all nonzero gaps $\Delta \neq 0$ simultaneously (`not_containsInfArithProg_avoidSet`). Both `exists_avoidSet_posGap_mainResult` and `exists_avoidSet_mainResult` are provided.
- **Measurability conventions**: Following Section 1 ("If $A$ is measurable, we write $|A|$ for its Lebesgue measure"), statements asserting Lebesgue measure bounds on arbitrary subsets carry explicit `NullMeasurableSet` (Lebesgue measurability) or `MeasurableSet` (Borel measurability) predicates, whereas `exists_twoSidedArithProg_of_volume_compl_lt_top` holds for arbitrary subsets `S : Set ℝ` with finite outer-measure complement `volume Sᶜ < ⊤`.
