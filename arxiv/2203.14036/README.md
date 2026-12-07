# On the Treewidth of Generalized Kneser Graphs (`arXiv:2203.14036v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Klaus Metsch, *On the treewidth of generalized Kneser graphs* (`arXiv:2203.14036v1`, 2022).

## Source & Attribution

- **Title**: *On the treewidth of generalized Kneser graphs*
- **Author(s)**: Klaus Metsch
- **Copyright**: Copyright © 2022 Klaus Metsch (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.14036 (`arXiv:2203.14036v1`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

For positive integers $n, k, t$ with $k > t \ge 1$ and $n > 2k - t$, the generalized Kneser graph $K(n, k, t)$ has vertex set $\binom{[n]}{k}$, with two distinct $k$-subsets adjacent if and only if their intersection has cardinality strictly less than $t$.

Every definition, cited result, lemma, proposition, theorem, corollary, and remark in `arXiv:2203.14036v1`—including the $p$-separator existence theorem of Robertson and Seymour, Wilson's exact $t$-intersecting theorem, and the earlier bound of Liu, Cao, and Lu—is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero custom axioms under `namespace Papers.arxiv_2203_14036`:

- **General upper bound and strict non-tightness below Wilson's threshold** (Theorem 1.2 / Proposition 2.3): for all $k > t > 0$ and $n > 2k - t$,
  $$\mathrm{tw}(K(n, k, t)) \le \binom{n}{k} - \binom{n - t}{k - t} - 1,$$
  with strict inequality whenever $n < (t + 1)(k + 1 - t)$.
- **Constant-gap exactness** (Theorem 1.3, Corollary 2.9, Remark 2.10, and Abstract biconditional): for every integer $c \ge 1$, defining
  $$K(c) = c - 1 + 3 \sum_{s=1}^{c} \binom{c - 1}{s - 1} \binom{c + 1}{s} \binom{c + s}{s} \frac{1}{c^{s - 1}} > 2c,$$
  every $k \ge K(c)$, $t = k - c$, and $n > 2k - t$ satisfies
  $$\mathrm{tw}(K(n, k, t)) = \binom{n}{k} - \binom{n - t}{k - t} - 1 \iff n \ge (t + 1)(k + 1 - t),$$
  together with the sharp refined thresholds $K'(1) = 12$, $K'(2) = 54$, $K'(3) = 195$, and $K'(4) = 626$.
- **Cubic lower bound on $n$ for all $k > t > 1$** (Theorem 1.4 and Corollary 2.11): the equality
  $$\mathrm{tw}(K(n, k, t)) = \binom{n}{k} - \binom{n - t}{k - t} - 1$$
  holds whenever $n \ge 6k(k + 1 - t)(k - t)$ for $2 \le t \le 16$, or $n \ge \frac{t - 1}{\ln t} k(k + 1 - t)(k - t)$ for $t \ge 17$, as well as under the earlier binomial bound $n \ge 2(k - t)(t + 1)\binom{k}{t} + k + t + 1$ of Liu, Cao, and Lu (Theorem 1.1).

## Section-to-Module Mapping

| Source section / item (`arXiv:2203.14036v1`) | Module | Key Lean declarations (`Papers.arxiv_2203_14036`) |
|:--- |:--- |:--- |
| §1 Generalized Kneser graph $K(n, k, t)$ & $t = 1$ specialization | `Papers/arxiv_2203_14036/UpperBound.lean` | `generalizedKneserGraph`, `generalizedKneserGraph_one_eq_kneserGraph`, `card_vertex_generalizedKneserGraph`, `generalizedKneserGraph_ne_bot_iff` |
| §1 Theorem 1.1 (Liu–Cao–Lu bound) | `Papers/arxiv_2203_14036/LiuCaoLu.lean` | `treewidth_generalizedKneserGraph_eq_of_liuCaoLu_bound`, `treewidth_generalizedKneserGraph_two_eq_of_cubic_bound` |
| §2 Star decomposition bound `(4)`, Lemma 2.1, Corollary 2.2, Theorem 1.2 / Proposition 2.3, Result 2.5 (Wilson) | `Papers/arxiv_2203_14036/UpperBound.lean` | `treewidth_le_max_maxDegree_sub_indepNum`, `choose_sub_add_mul_choose_add_sum_le_choose`, `maxDegree_generalizedKneserGraph_le_sub`, `indepNum_generalizedKneserGraph`, `treewidth_generalizedKneserGraph_le`, `treewidth_generalizedKneserGraph_lt_of_lt` |
| §2 Vertex $p$-separators, Result 2.4 (Robertson–Seymour), component-union bipartition | `Papers/arxiv_2203_14036/Separator.lean` | `IsPSeparator`, `exists_isPSeparator_ncard_le_treewidth_add_one`, `exists_biPartition_of_isPSeparator` |
| §2 Lemma 2.6, Lemma 2.7, Theorem 2.8 | `Papers/arxiv_2203_14036/SeparatorLowerBound.lean` | `intChoose`, `metschF`, `monotone_metschF`, `ncard_ge_of_isPSeparator_generalizedKneserGraph`, `treewidth_generalizedKneserGraph_eq_of_sum_le` |
| Abstract, §1 Theorem 1.3, §2 Corollary 2.9, Remark 2.10 | `Papers/arxiv_2203_14036/ConstantGap.lean` | `metschK`, `treewidth_generalizedKneserGraph_eq_of_metschK_le`, `exists_threshold_treewidth_generalizedKneserGraph`, `exists_threshold_treewidth_generalizedKneserGraph_iff`, `metschRefinedBound`, `treewidth_generalizedKneserGraph_eq_of_sub_eq_one`, `treewidth_generalizedKneserGraph_eq_of_sub_eq_two`, `treewidth_generalizedKneserGraph_eq_of_sub_eq_three`, `treewidth_generalizedKneserGraph_eq_of_sub_eq_four` |
| §1 Theorem 1.4, §2 Corollary 2.11 | `Papers/arxiv_2203_14036/GeneralBound.lean` | `metschSeries`, `treewidth_generalizedKneserGraph_eq_of_add_bound`, `treewidth_generalizedKneserGraph_eq_of_bound` |
| Paper umbrella | `Papers/arxiv_2203_14036.lean` | Re-exports all six modules above |
