# Large $p$-core $p'$-partitions and walks on the additive residue graph (`arXiv:2207.01824v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Eoghan McDowell, *Large $p$-core $p'$-partitions and walks on the additive residue graph*, [`arXiv:2207.01824v2`](https://arxiv.org/abs/2207.01824).

## Source & Attribution

- **Title**: *Large $p$-core $p'$-partitions and walks on the additive residue graph*
- **Author**: Eoghan McDowell
- **Copyright**: Copyright (c) 2022 Eoghan McDowell
- **Identifier**: [`arXiv:2207.01824v2`](https://arxiv.org/abs/2207.01824)
- **License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode)), provided without warranties (see Section 5 of the legal code).
- **Adaptation notice**: This Lean 4 development is an AI-generated adaptation translating the mathematical definitions, statements, and proofs of the source paper into Lean 4. No endorsement by the original author is implied.

## Overview & Scope

Every formalizable compiled definition, lemma, proposition, theorem, corollary, remark, figure, and table in `p-core_pprime-partitions_arxiv2.tex` (`arXiv:2207.01824v2`) is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2207_01824`, built directly on canonical `Mathlib` and `PaperLib` carriers (`Nat.Partition`, `Nat.Partition.IsCore`, `YoungDiagram`, `YoungDiagram.betaSet`, and `ZMod p`):

1. **Abacus characterization & size formula (Section 2)**: $p'$-partitions, $p$-core $p'$-partitions, bead multiplicities $b_i$, the exact size polynomial in $(b_1, \dots, b_{p-1})$ (Lemma 2.2), rightmost bead shifting (Lemma 2.3), the abacus residue sequence criterion (Definitions 2.4–2.5, Figure 2.1), the $O(p^6)$ upper bound for primes $p$ (Proposition 2.6, with composite $p = 4$ sharpness witness), and the remark after Proposition 2.6 showing that adding a bead to an abacus can decrease partition size.
2. **Explicit $\Omega(p^6)$ family (Section 3)**: construction of an explicit $p$-core $p'$-partition of size $\frac{1}{96}(p^6 + 6p^4 - 24p^3 + 89p^2 - 120p - 48)$ for every odd prime $p$ (Proposition 3.1).
3. **Walks on the additive residue graph $\mathcal{G}_p$ (Section 4)**: bijections between valid walks on $\mathcal{G}_p$, valid row-multiplicity sequences, and rightmost $p$-core $p'$-partitions (Definition 4.1, Section 4.1, Figures 4.1–4.2); positivity of row multiplicities and $(p-1)$-recurrence of longest walks and largest partitions (Definition 4.2, Lemmas 4.3–4.4, Proposition 4.5); existence and uniqueness of the longest walk on $\mathcal{G}_p$ (Theorem 4.6); general row-replacement size comparisons for $0 \le u < v$ with $vi \ge u(i+1)$ (Lemma 4.7, Figure 4.3); existence and uniqueness of the largest $p$-core $p'$-partition and its correspondence with the longest walk (Theorem 4.8); and row-multiplicity symmetry $m_i = m_{p-i}$ ($2 \le i \le p-2$) and $m_1 = m_{p-1} + 1$ (Corollary 4.9).
4. **Appendix Tables (Appendix A)**: exact computational verification of the optimal row-multiplicity tuples (Table 1) and explicit, largest, and upper-bound partition sizes (Table 2) for all 13 odd primes $3 \le p \le 43$.

## Module Map

| Source item (`arXiv:2207.01824v2`) | Lean module | Key declarations |
| :--- | :--- | :--- |
| Section 2, Definition 2.1, Lemma 2.2 | [`Basic.lean`](Papers/arxiv_2207_01824/Basic.lean) | `IsPPrimePartition`, `IsPCorePPrime`, `beadMult`, `abacusBetaSet`, `ofBeadMult`, `two_mul_card_eq_of_isCore`, `card_rat_eq_of_isCore` |
| Section 2, Definitions 2.4–2.5, Figure 2.1 | [`AbacusSequence.lean`](Papers/arxiv_2207_01824/AbacusSequence.lean) | `IsRightmostAbacus`, `rowMult`, `ofRowMult`, `abacusResidueSeq`, `isPPrimePartition_iff_zero_notMem_abacusResidueSeq`, `delta_rowMult_two_mul_card`, `fig_abacus_parameters_five` |
| Section 2, Lemma 2.3 | [`RightmostBound.lean`](Papers/arxiv_2207_01824/RightmostBound.lean) | `exists_rightmost_gt_of_not_isRightmost`, `isRightmost_of_isLargest` |
| Section 2, Proposition 2.6 & Remark | [`UpperBound.lean`](Papers/arxiv_2207_01824/UpperBound.lean) | `twentyFour_mul_card_le_upper_bound`, `card_rat_le_upper_bound`, `upper_bound_fails_composite_four`, `adding_bead_may_decrease_card` |
| Section 1 & Section 3, Proposition 3.1 | [`ExplicitFamily.lean`](Papers/arxiv_2207_01824/ExplicitFamily.lean) | `explicitRowMult`, `explicitPartition`, `isPCorePPrime_explicitPartition`, `ninetySix_mul_card_explicitPartition`, `card_rat_explicitPartition`, `explicitPartition_small_primes` |
| Section 4.1–4.2, Definitions 4.1–4.2, Figures 4.1–4.2, Lemmas 4.3–4.4 | [`AdditiveResidueGraph.lean`](Papers/arxiv_2207_01824/AdditiveResidueGraph.lean) | `AdditiveResidueWalk`, `additiveResidueWalkEquivRowMult`, `additiveResidueWalkEquivRightmostPartition`, `fig_Gcal_five_edge_reversal`, `fig_walk_on_Gcal_five`, `IsPSubOneRecurrent`, `rowMult_pos_of_isLargest`, `walk_uses_all_labels_of_isLongest`, `not_reachable_succ_final_endpoint` |
| Section 4.2–4.3, Proposition 4.5 & segment decomposition | [`Recurrence.lean`](Papers/arxiv_2207_01824/Recurrence.lean) | `isPSubOneRecurrent_of_isLargest`, `isPSubOneRecurrent_of_isLongest`, `RecurrentSegment`, `RecurrentSegment.dual`, `rowMultOfSegments`, `exists_segments_of_isPSubOneRecurrent` |
| Section 4.3, Lemma 4.7 & Figure 4.3 | [`RowReplacement.lean`](Papers/arxiv_2207_01824/RowReplacement.lean) | `card_ofRowMult_lt_replace_gaps`, `card_ofRowMult_lt_replace_gaps_pred`, `card_ofRowMult_lt_replace_beads`, `card_ofRowMult_lt_replace_beads_pred`, `fig_abaci_replacements_seven`, `card_ofRowMult_lt_of_segment_replace` |
| Section 4.3, Theorems 4.6 & 4.8, Corollary 4.9 | [`MainResults.lean`](Papers/arxiv_2207_01824/MainResults.lean) | `optimalSegment`, `optimalRowMult`, `longestWalk`, `existsUnique_longest_walk`, `largestPCorePPrime`, `existsUnique_largest_pCorePPrime`, `rowMult_largestPCorePPrime_symm`, `rowMult_largestPCorePPrime_one_eq_succ` |
| Appendix A, Tables 1 & 2 | [`AppendixTables.lean`](Papers/arxiv_2207_01824/AppendixTables.lean) | `cardOfRowMultNat`, `optimalRowMultList`, `appendix_table_one_small_primes`, `appendix_table_two_small_primes` |

## Formalization Notes

None.
