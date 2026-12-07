# Optimal Strategies for Static Black-Peg AB Game With Two and Three Pegs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gerold Jäger and Frank Drewes, *Optimal Strategies for Static Black-Peg AB Game With Two and Three Pegs* (`arXiv:2210.04652v1`, 2022-10-10).

## Formalization Notes

Gerold Jäger and Frank Drewes, *Optimal Strategies for Static Black-Peg AB Game With Two and Three Pegs* (`arXiv:2210.04652v1`, 2022-10-10).

None.

## Source & Attribution

- **Title**: *Optimal Strategies for Static Black-Peg AB Game With Two and Three Pegs*
- **Author(s)**: Gerold Jäger, Frank Drewes
- **Copyright**: Copyright © 2022 Gerold Jäger, Frank Drewes (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.04652 (`arXiv:2210.04652v1`); arXiv math.CO (2022) (extending a preliminary conference version in *Proceedings of COCOA 2017*, LNCS 10628, pp. 409–424).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every mathematical definition, remark, observation, strategy table, claim, lemma, and theorem in Sections 1–4 of `arXiv:2210.04652v1` is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no imported megatheorems and no conditional or open-conjecture hypotheses. Section 5 of the paper consists solely of informal concluding remarks and future-work directions on `p > 3` pegs and graph metric dimension.

In the Static Black-Peg AB Game with `p` pegs and `c` colors, both secrets and questions are injective color assignments `Codeword p c := Fin p ↪ Fin c` without color repetition. A static strategy of `k` main questions (`Strategy p c := List (Codeword p c)`) is called a `(k + 1)`-strategy (counting the final secret-revealing guess) and is feasible (`IsFeasible S`) when the vector of black-peg overlap counts `answerProfile S` is injective on `Codeword p c`. Writing `s(p, c)` (`optimalStrategyNum p c`) for the minimum `m` such that a feasible `m`-strategy exists:

- **One peg (`p = 1`, `c ≥ 1`)**: `s(1, c) = c` (`optimalStrategyNum_one`, `isOptimal_strategyOnePeg`).
- **Two pegs (`p = 2`, `c ≥ 2`)**: `s(2, c) = ⌈4c / 3⌉₊ - 1` (`optimalStrategyNum_two`, `strategyTwoPegs_feasible_and_optimal`), proved via an iterative block construction from base strategies for `c ∈ {2, 3, 4}` paired with a peg-multiplicity lower bound on `(1, 1)`-questions.
- **Three pegs and three colors (`p = 3`, `c = 3`)**: no feasible `4`-strategy exists and `s(3, 3) = 5` (`not_exists_isFeasible_threePegs_threeColors_kThree`, `optimalStrategyNum_three_three`).
- **Three pegs (`p = 3`, `c ≥ 4`)**: `s(3, c) = ⌊(3c - 1) / 2⌋₊` (`optimalStrategyNum_three`, `strategyThreePegs_feasible_and_optimal`), proved by combining six feasible base strategies for `c ∈ {4, 5, 6, 7, 8, 9}` (with verified `2`-peg column-removal feasibility) and `9`-question `6`-color iterated blocks with normal-form and multiplicity bounds on `(1, 1, 1)`-, `(1, 1, ≥2)`-, `(1, ≥2, 1)`-, and `(≥2, 1, 1)`-questions for even and odd `c ≥ 5`.

## Section-to-Module Mapping

All declarations reside in `namespace Papers.arxiv_2210_04652` and are re-exported by `Papers/arxiv_2210_04652.lean`.

| Source section (`arXiv:2210.04652v1`) | Lean module | Main contents and declarations |
|:--- |:--- |:--- |
| Sections 1–2 (Introduction, Preliminaries, Remark 1, Definition 1) | `Papers/arxiv_2210_04652/Preliminaries.lean` | `Codeword`, `Strategy`, `blackPegs`, `answerProfile`, `IsFeasible`, `IsKPlusOneStrategy`, `IsOptimal`, `optimalStrategyNum`, `strategyOnePeg`, `optimalStrategyNum_one`, overlap/disjointness predicates, `pegColorCount`, `missingColors`, `onceColors`, `PegSpec`, `typedQuestions`, `relabelStrategy`, `permutePegsStrategy` |
| Section 3 (Subsections 3.1–3.3, Tables 1–2, Theorem 1, Remark 2, Observation 1, Lemma 1) | `Papers/arxiv_2210_04652/TwoPegs.lean` | `baseTwoPegs2`–`baseTwoPegs4`, `iterBlockTwoPegs`, `strategyTwoPegs`, `remark2a_mastermind_comparison`, `remark2b_mastermind_comparison`, `obs1a_mod_zero`–`obs1c_mod_two`, `isFeasible_strategyTwoPegs`, `lem1a_missingColors_card_le_one`–`lem1e_card_oneOne_le_three`, `length_ge_of_isFeasible_twoPegs`, `isOptimal_strategyTwoPegs`, `optimalStrategyNum_two` |
| Section 4, Subsections 4.1–4.2 (Tables 3–7, Remark 3, Observations 2–3, `3`-peg feasibility) | `Papers/arxiv_2210_04652/ThreePegsFeasibility.lean` | `strategyThreePegsThreeColors`, `optimalStrategyNum_three_three`, `baseThreePegs4`–`baseThreePegs9`, `iterBlockThreePegs`, `strategyThreePegs`, `strategyNum_even_add_two`, `strategyNum_odd_add_one`, `dropPegStrategy`, `exampleFourColors`, `exampleTenColors`, `not_isFeasible_exampleTenColors`, `isFeasible_strategyThreePegs` |
| Section 4, Subsection 4.3 (Lemmas 2–3) | `Papers/arxiv_2210_04652/ThreePegsNormalForms.lean` | `spec111`, `spec11Star`, `spec1Star1`, `specStar11`, `spec11Ge2`, `spec1Ge21`, `specGe211`, `twoOneQuestions`, `lem2a_missingColors_card_le_one`–`lem2g_two_Star11_normal_form`, `lem3a_no_extra_star_of_two_111`–`lem3d_card_111_le_one_of_all_missing` |
| Section 4, Subsection 4.3 (Lemmas 4–5) | `Papers/arxiv_2210_04652/ThreePegsLemmas.lean` | `lem4a_card_twoOne_le_three_of_has_111`, `lem4b_card_twoOne_le_three_of_all_missing`, `lem5a_card_twoOne_le_six_of_no_111`, `lem5b_card_twoOne_le_five_of_no_111_and_two_missing` |
| Section 4, Subsections 4.1 & 4.3 (Theorem 2, `c = 4` optimality, Observation 4, Claims 1–4, `c ≥ 5` optimality) | `Papers/arxiv_2210_04652/ThreePegsOptimality.lean` | `lem2f_counterexample_fourColors`, `optimalStrategyNum_three_four`, `obs4_onceColors_sum_sub_le_length`, `claim1_even_missing_color`–`claim4_odd_no_missing_color`, `length_ge_of_isFeasible_threePegs`, `isOptimal_strategyThreePegs`, `strategyThreePegs_feasible_and_optimal`, `optimalStrategyNum_three` |
| Section 5 (Conclusions and Future Work) | — | Informal discussion of open directions (`p > 3` pegs and metric dimension of Hamming graphs); no formal theorems |
