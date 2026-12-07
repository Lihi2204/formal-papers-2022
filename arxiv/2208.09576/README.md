# Formalization of *"Two eggs any style -- generalizing egg-drop experiments"* (`arXiv:2208.09576v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Two eggs any style -- generalizing egg-drop experiments*
- **Author(s)**: Harold R. Parks, Dean C. Wills
- **Copyright**: Copyright © 2022 Harold R. Parks, Dean C. Wills (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.09576 (`arXiv:2208.09576v1`); DOI: https://doi.org/10.2478/rmm-2025-0001; Published (math.CO, DOI 10.2478/rmm-2025-0001)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete Lean 4 formalization of Harold R. Parks and Dean C. Wills, *"Two eggs any style -- generalizing egg-drop experiments"* (`arXiv:2208.09576v1`, 2022-08-20), organized inside `namespace Papers.arxiv_2208_09576` under standard Lean axioms.

All definitions, lemmas, propositions, theorems, algorithms, tables, and figure constructions in the paper are formalized faithfully without invented regularity assumptions, reusing canonical `Mathlib` `BinaryTree` and `catalan` together with `kBonacci`. Boundary discrepancies at $k = 0$ in Theorems 3.6 and 3.8, together with minor typographical/formula slips in Sections 1 and 3, are documented with verified counterexamples and adjusted formulations in [Formalization Notes](#formalization-notes).

## Module Map

- [`Papers/arxiv_2208_09576.lean`](Papers/arxiv_2208_09576/): Root module importing and re-exporting the five submodules below.
- [`Papers/arxiv_2208_09576/Theory.lean`](Papers/arxiv_2208_09576/Theory.lean): Normal binary decision problems (`IsNormalProblem`, Definition 2.1), solution uniqueness (Definition 2.2), ordered hybrid tables (`orderedTable`), full binary tree indexing and inorder successor/predecessor characterizations (`inorderSucc?_inner_eq_head_right`, `inorderPred?_inner_eq_getLast_left`, Lemma 2.5; `inorderSucc?_leaf_ancestor_left`, `inorderPred?_leaf_ancestor_right`, Corollary 2.6), Knuth symmetric-order labeling (`knuthLabel_solvesProblem`, `knuthLabel_isNonRedundant`, `nonRedundant_eq_knuthLabel`, Theorem 2.7), joint-hypothesis witness (`exists_normal_nonRedundant_witness`), Figure 1 (`figEightTwo`), and depth-3 truncation (`figEightTwo_truncateShape_three`).
- [`Papers/arxiv_2208_09576/EggDrop.lean`](Papers/arxiv_2208_09576/EggDrop.lean): Bundled egg-drop problem (`EggDropProblem`, `EggRule` for Standard, Replacement, Bonus, and constant-loss/gain variants), normality (`isNormalProblem_eggDropProblem`, Proposition 2.8), egg-supply validity along decision trees (`ValidEggSupply`), solution ranges (`solutionRangeMin`, `solutionRangeMax`, Definition 2.9, with `figEightTwo_solutionRange_right`), non-redundancy reduction (`makeNonRedundant_correct`, Proposition 2.10), breadth-first non-redundancy transformation (`algNonRedundantBF`, Algorithm 2.11, with strict reduction witness `redundantEggTree`), and optimality bridge (`exists_knuthShape_of_solves_eggDrop`).
- [`Papers/arxiv_2208_09576/StandardReplacement.lean`](Papers/arxiv_2208_09576/StandardReplacement.lean): Maximal egg-constrained decision trees (`eggShapeTree`, `eggDecisionTree`, `eggDropHeight`, `maxEggDropFloors_iff`), saturation for `d ≤ k` (`eggDropHeight_standard_le`, `eggDropHeight_replacement_le`, `eggDropHeight_bonus_le`, `eggDropLeaves_bonus_lt`), Standard Eggs closed form (`standardEggDropLeaves_eq_sum_choose`, `standardEggDropHeight_eq_sum_choose`, `maxEggDropFloors_standard_iff`, Theorem 3.1), `kBonacci` (equations `(1)`–`(2)`), run-length word specification and count (`noConsecFalse_eq_true_iff_not_infix`, `noConsecFalse_ofFn_iff`, `noConsecFalse_card_eq_kBonacci`, Lemma 3.2), Dunkel's partial-sum identity (`dunkel_sum_eq`, equation `(3)`), unconditional Replacement Eggs closed form (`replacementEggDropHeight_eq`, `maxEggDropFloors_replacement_iff`, Theorem 3.4), Figures 3 and 4, Table 2 rows for Standard and Replacement Eggs, and Section 1/3 typographical witnesses.
- [`Papers/arxiv_2208_09576/Ballot.lean`](Papers/arxiv_2208_09576/Ballot.lean): Ballot sequence counts $G_k(m,n)$ (`ballotSeqCount`, `mem_ballotSeqSet_iff_partialSum`, Definition 3.5), reflection bijection (`reflectAfterHit`, Figure 6 witness `fig6_reflect_example`), Theorem 3.6 (`ballotSeqCount_eq_of_pos`), explicit $k = 0$ disproofs (`not_theorem_3_6_at_zero`, `ballotSeqCount_zero_zero_zero`, `ballotSeqCount_zero_one_zero`), Catalan specialization (`ballotSeqCount_one_self_eq_catalan`, Remark 3.7), and exact divisibility/rational forms (`dvd_mul_choose_bonus`, `ballotSeqCount_catalan_term_rat`).
- [`Papers/arxiv_2208_09576/BonusEggs.lean`](Papers/arxiv_2208_09576/BonusEggs.lean): Bonus Eggs tree-leaf counts (`bonusZeroLeaves`, `bonusPosLeaves`, wired to `shapeLeaves` via `bonusZeroLeaves_eq_tree_count` and `bonusPosLeaves_eq_tree_count`), Theorem 3.8 (`bonusZeroLeaves_eq_zero_of_lt`, `bonusPosLeaves_eq_two_pow_of_lt`, `bonusZeroLeaves_eq_of_pos`, `bonusPosLeaves_eq_of_pos`, `bonusEggDropHeight_eq_of_pos`, exact rational identities `bonusZeroLeaves_cast_eq_of_pos`, `bonusEggDropHeight_cast_eq_of_pos`, solvability `maxEggDropFloors_bonus_iff_of_pos`, and $k = 0$ boundary formulas), Figure 5 depth-level Catalan count (`bonusZeroLeaves_one_odd_sub_even`, `fig5_bonus_new_zero_leaves_catalan`), and Table 2 rows for Bonus Eggs (`table2_bonus_exact`).

## Formalization Notes

This section records the exact mathematical boundary discrepancies and typographical slips found in Harold R. Parks and Dean C. Wills, *"Two eggs any style -- generalizing egg-drop experiments"* (`arXiv:2208.09576v1`), together with the verified Lean 4 counterexamples and sharp amended formulations in [`Papers/arxiv_2208_09576/Ballot.lean`](Papers/arxiv_2208_09576/Ballot.lean), [`Papers/arxiv_2208_09576/StandardReplacement.lean`](Papers/arxiv_2208_09576/StandardReplacement.lean), and [`Papers/arxiv_2208_09576/BonusEggs.lean`](Papers/arxiv_2208_09576/BonusEggs.lean).

### 1. Theorem 3.6, equation `(5)` (`AnyStyle-2022.08.19-preprint.tex:1173-1185`)

- **Statement in `arXiv:2208.09576v1`**:
  > For $k$, $m$ and $n$ non-negative integers with $n \le m+k$, it holds that (equation `(5)`)
  > $$G_k(m,n) = \begin{cases} \binom{m+n}{n} & \text{if } n < k, \\ \binom{m+n}{n} - \binom{m+n}{n-k} & \text{otherwise.} \end{cases}$$

- **Mathematical discrepancy at $k = 0$**:
  Definition 3.5 (`AnyStyle-2022.08.19-preprint.tex:1159-1171`) defines $G_k(m,n)$ via equation `(4)` ($a_1 + a_2 + \cdots + a_i > -k$ whenever $1 \le i \le m+n$, `AnyStyle-2022.08.19-preprint.tex:1164-1166`) and explicitly observes (`AnyStyle-2022.08.19-preprint.tex:1168-1170`, referring specifically to equation `(4)` inside Definition 3.5) that for $m = n = 0$ the hypothesis $1 \le i \le m+n$ of equation `(4)` is false, so $G_k(0,0) = 1$ holds for every $k \ge 0$ (including $k = 0$). However, specializing Theorem 3.6 (equation `(5)`) to $k = m = n = 0$ (and more generally $k = 0$, $n = 0$, any $m \ge 0$, where $n \le m + 0$) enters the "otherwise" branch ($0 \not< 0$) and yields
  $$\binom{m+0}{0} - \binom{m+0}{0} = 1 - 1 = 0 \ne 1 = G_0(m,0).$$

- **Formalized counterexamples and adjusted formulation**:
  - `Papers.arxiv_2208_09576.not_theorem_3_6_at_zero` disproves the unguarded $k \ge 0$ statement of Theorem 3.6 under standard Lean axioms.
  - `Papers.arxiv_2208_09576.ballotSeqCount_zero_zero_zero` and `ballotSeqCount_zero_one_zero` witness $G_0(0,0) = 1$ and $G_0(1,0) = 1$.
  - `Papers.arxiv_2208_09576.ballotSeqCount_eq_of_pos` restricts Theorem 3.6 to `1 ≤ k` (and `n ≤ m + k`), proving the exact formula under its sharp domain of validity.

### 2. Theorem 3.8 (`AnyStyle-2022.08.19-preprint.tex:1260-1289`)

- **Statement in `arXiv:2208.09576v1`**:
  > With Bonus Eggs starting with $k$ eggs, the tree of depth $d < k$ has $2^d$ leaves and $2^d - 1$ inner nodes. For the tree of depth $k \le d$, set $\alpha = \lfloor (d-k)/2 \rfloor$ and $\beta = \lfloor (d-k+1)/2 \rfloor$; then the tree has
  > $$Z_k(d) = \sum_{m=0}^\alpha \frac{k}{2m+k}\binom{2m+k}{m}$$
  > leaves with no remaining eggs and $M_k(d) = \sum_{n=\beta}^{\beta+k-1}\binom{d}{n}$ leaves that still have eggs, and height $H_{\mathcal{B},k}(d) = \sum_{m=1}^\alpha \frac{k}{2m+k}\binom{2m+k}{m} + \sum_{n=\beta}^{\beta+k-1}\binom{d}{n}$.

- **Mathematical discrepancy at $k = 0$ ($0 = k \le d$)**:
  Starting with $k = 0$ eggs, the root of the Bonus Eggs tree already has $0$ remaining eggs and is immediately a single zero-egg leaf, so $Z_0(d) = 1$, $M_0(d) = 0$, and $H_{\mathcal{B},0}(d) = 0$ for every $d \ge 0$. Specializing Theorem 3.8 to $k = 0 \le d$ yields $Z_0(d) = 0 \ne 1$ (and the $m = 0$ summand $\frac{k}{2m+k}\binom{2m+k}{m}$ has an indeterminate $0/0$ factor at $k = m = 0$).

- **Formalized counterexamples and adjusted formulations**:
  - `Papers.arxiv_2208_09576.bonusZeroLeaves_zero_zero`, `bonusZeroLeaves_zero_k`, `bonusPosLeaves_zero_k`, and `eggDropHeight_bonus_zero_k` prove the exact $k = 0$ boundary values $Z_0(d) = 1$, $M_0(d) = 0$, and $H_{\mathcal{B},0}(d) = 0$.
  - `Papers.arxiv_2208_09576.bonusZeroLeaves_eq_of_pos`, `bonusPosLeaves_eq_of_pos`, `bonusEggDropHeight_eq_of_pos`, `bonusZeroLeaves_cast_eq_of_pos`, and `bonusEggDropHeight_cast_eq_of_pos` restrict Theorem 3.8 to `1 ≤ k` and `k ≤ d`, proving the exact formulas under their sharp hypotheses.

### 3. Minor Prose & Formula Typos (Sections 1 & 3)

1. **Section 1, Figure 1 commentary (`AnyStyle-2022.08.19-preprint.tex:262-264`)**:
   The text states that removing depth-$4$ nodes from the $2$-egg $10$-story tree leaves $7$ leaves for a "$7$-story building"; $7$ leaves correspond to $7 - 1 = 6$ internal nodes (a $6$-story building, $H_{\mathcal{S},2}(3) = 6$). Verified in `Papers.arxiv_2208_09576.figEightTwo_truncateShape_three` (`numLeaves = 7 ∧ numNodes = 6`) and `section1_three_drops_two_eggs_six_not_seven` (`eggDropHeight .standard 2 3 = 6 ∧ ≠ 7`).
2. **Section 3, saturation formula (`AnyStyle-2022.08.19-preprint.tex:669`)**:
   The display writes $H_{*,*}(d) = 2^{d-1}$ instead of $2^d - 1$ (as correctly given in the companion footnote). Verified in `eggDropHeight_le_eq` ($H = 2^d - 1$ for $d \le k$) and `section3_sat_not_two_pow_sub_one` ($H_{\mathcal{S},3}(2) = 3 \ne 2^{2-1}$).
3. **Section 3.2, proof of Lemma 3.2 (`AnyStyle-2022.08.19-preprint.tex:853`)**:
   For $0 \le n < k$, the proof writes $F_{n+k}^{(k)} = 2^k$ instead of $2^n$. Verified in `kBonacci_add_eq_two_pow_of_pos` ($F_{n+k}^{(k)} = 2^n$) and `section3_2_kBonacci_not_two_pow_k` ($F_{0+2}^{(2)} = 1 \ne 2^2$).
