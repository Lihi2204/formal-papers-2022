# Constrained Error Pattern Generation for GRAND (`arXiv:2205.11773v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: Constrained Error Pattern Generation for GRAND
- **Authors**: Mohammad Rowshan, Jinhong Yuan
- **Copyright**: Copyright © 2022 Mohammad Rowshan and Jinhong Yuan (retained under CC BY 4.0)
- **Source**: <https://arxiv.org/abs/2205.11773> (`arXiv:2205.11773v1`, presented at IEEE ISIT 2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided without warranties of any kind (see Section 5 of CC BY 4.0).
- **Modifications / Adaptation Notice**: This directory contains an AI-generated Lean 4 formalization adapted from `arXiv:2205.11773v1`, translating and proving the paper's mathematical definitions, lemmas, examples, and search-space reduction theorems in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, equations, remarks, figures, worked examples, and analytical theorems in Sections 1–5 of `arXiv:2205.11773v1`, proved in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s:

- **Sections 1–2 & Figure 3**: AWGN maximum-likelihood decoding with BPSK modulation, equivalence with minimum soft-reliability error weight subject to parity-check syndrome constraints, ORBGRAND logistic weight and bijection with distinct-part integer partitions bounded by block length `n`, invariance of parity-check codes and dual-code bases under elementary row additions and row permutations, and candidate-list pruning preserving the first valid error pattern while strictly reducing query index whenever a pruned candidate precedes it.
- **Section 3 & Figures 1–2**: Relative syndrome reformulation around the all-zero error pattern, parity characterization of support intersections modulo 2, nested support splitting via binary row XOR (`h_{j_1} ⊕ h_{j_2}`) for two, three, and `p` nested parity-check rows, existence of a coordinate permutation mapping disjoint support sets onto contiguous intervals, worked `n = 8` example (`Example 1`), progressive syndrome updates across ORBGRAND integer partitioning phases, and full verification of all integer partitions of `w_L = 11` for `n = 8` (`Example 2`, Figure 2).
- **Sections 4–5**: Binomial and cardinality proofs that `p` pairwise disjoint nonempty parity-check constraints reduce the binary error-pattern search space from `2^n` to `2^{n-p}` (`Lemma 1`, Eq. (17)), extensions to strictly nested chains and arbitrary linearly independent parity-check rows, and concrete parameter instantiations for `eBCH(128, 106)` (`2^128 → 2^127 → 2^126`) and `PAC(64, 44)` (`2^64 → 2^63 → 2^62 → 2^61`).

Empirical Monte Carlo simulation plots of block error rate (BLER) and average query counts across SNR values (Section 5, Figures 4–5 and table) are numerical experiments rather than analytical theorems and are outside the theorem scope.

## Module Structure

| Module | Paper Section(s) | Key Formalized Results |
|:--- |:--- |:--- |
| [`Papers/arxiv_2205_11773/Preliminaries.lean`](Papers/arxiv_2205_11773/Preliminaries.lean) | Sections 1–2, Eq. (1)–(4), Fig. 3 | `errSupport`, `awgnDensity`, `mlCodeword_iff_min_softErrorWeight`, `logisticWeight`, `orbgrandPartitionEquiv`, `card_logisticWeight_eq_card_boundedDistinctPartitions`, `checkedBy_rowAdd_eq`, `isBasis_euclideanDual_of_isParityCheckMatrix`, `filter_find?_eq_of_valid_subset`, `findIdx_filter_lt` |
| [`Papers/arxiv_2205_11773/ConstrainedGeneration.lean`](Papers/arxiv_2205_11773/ConstrainedGeneration.lean) | Section 3, Eqs. (5)–(14), Remarks 1–3, Examples 1–2, Figs. 1–2 | `syndrome`, `relativeSyndrome_eq`, `dotProduct_zmod2_eq_card_inter`, `syndrome_eq_zero_iff_card_inter`, `parityConstraint`, `parityConstraint_two_rows_iff`, `parityConstraint_three_rows_iff`, `parityConstraint_nestedDiffRows_iff`, `exists_interval_perm_of_pairwiseDisjoint`, `example1_joint_parity_iff`, `intervalParity_insert_two_cases`, `example2_partitions_wL11` |
| [`Papers/arxiv_2205_11773/SearchSpaceAnalysis.lean`](Papers/arxiv_2205_11773/SearchSpaceAnalysis.lean) | Sections 4–5, Eqs. (15)–(17), Lemma 1 | `card_unconstrained_searchSpace`, `sum_choose_mod2_eq_two_pow_pred`, `card_singleConstraint_searchSpace_eq_two_pow`, `constrainedSearchSpace`, `card_constrainedSearchSpace_eq_prod_binomial`, `card_constrainedSearchSpace_eq_two_pow`, `card_nestedChain_searchSpace_eq_two_pow`, `card_linearIndependent_rows_searchSpace_eq_two_pow`, `ebch128_106_two_constraints_card`, `pac64_44_three_constraints_card` |
| [`Papers/arxiv_2205_11773.lean`](Papers/arxiv_2205_11773/) | Sections 1–5 | Root module re-exporting all formalization modules |
