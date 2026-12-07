# Prasatul Matrix: A Direct Comparison Approach (`arXiv:2212.00671v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory of the Prasatul matrix direct comparison framework for evolutionary optimization algorithms, proving all formalized results **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The items below document statement discrepancies observed when formalizing `bare_jrnl_main.tex` (`arXiv:2212.00671v1`) in Lean 4. All cited line numbers refer to the compiled body of `bare_jrnl_main.tex` prior to `\end{document}`.

1. **Sharp range of Direct Comparability (`DC`) vs. Theorem 1 (`bare_jrnl_main.tex:384-389`)**
   - **Source statement**: Theorem 1 states that D-scores ($DO$ and $DC$) have range $(-1, +1.5)$.
   - **Observation**: Because $U_b = \min_{1 \le i \le n} \min(p_i, q_i) \le q_k$ for every trial $k$, no trial can simultaneously satisfy $p_k > q_k$ (Comparability Level 3) and $p_k \in [O, U_b]$ (Optimality Level 1). Thus $\mathcal{L}_{31} = |L_3^c \cap L_1^o| = 0$ identically (`prasatulMatrix_lose_best_eq_zero`), forcing $C_3 = 0$ (`dComparabilityLevel_lose_prasatulMatrix`) and $DC = C_1 + 0.5\,C_2 \in [0, 1.5)$. The containment $DC \in (-1, 1.5)$ remains true (`directComparability_mem_Ioo`), while the sharp range is $[0, 1.5)$ (`directComparability_mem_Ico`, `not_exists_directComparability_lt_zero`, `exists_score_attainment_min`, `exists_directComparability_gt_sub`). This sharper lower bound also propagates to `ADC`, `PDC`, and `ODC` in Section 3 (`Ranking.lean`).

2. **Denominator in individual $K$-score component equations (`bare_jrnl_main.tex:320, 325, 330, 348, 353, 357`)**
   - **Source statement**: The six component display equations for $K_1^o, K_2^o, K_3^o$ and $K_1^c, K_2^c, K_3^c$ write the matrix trace $\sum \mathcal{L}_{ii}$ in the denominator, while the expanded equations for $KO$ (`line 340`) and $KC$ (`line 367`) use total trial count $n = \sum_{i,j} \mathcal{L}_{ij}$ in the denominator.
   - **Observation**: With trace normalization $\sum \mathcal{L}_{ii}$, the components $K_j^o$ and $K_i^c$ need not sum to $1$ and $KO, KC$ can exceed $1$ (or have denominator $0$ when the diagonal is empty). Theorem `exists_literalKTrace_gt_one` (`Algorithm.lean`) constructs an explicit monotone two-trial finite search-space instance where the literal trace formula (`literalOverallOptimalityTrace`) gives $K_1^o = 2 > 1$. The formalization normalizes `kOptimalityLevel` and `kComparabilityLevel` by total matrix count $\sum_{i,j} \mathcal{L}_{ij}$ (`matrixTotal`), matching eqs (340), (367), and Theorem 1 (`sum_kOptimalityLevel`, `sum_kComparabilityLevel`, `overallOptimalityOfMatrix_eq_expanded`, `overallComparabilityOfMatrix_eq_expanded`).

3. **Counter indexing formula in Algorithm 1 (`bare_jrnl_main.tex:458`)**
   - **Source statement**: Line 458 in Algorithm 1 ($\mathcal{L}$-Matrix Algorithm) assigns $k \gets i + j - 1$ for $i, j \in \{1, 2, 3\}$ before reading $\mathcal{L}_{ij} \gets c_k$.
   - **Observation**: For $(i, j) \in \{1, 2, 3\}^2$, the expression $i + j - 1$ ranges over $\{1, \dots, 5\}$, leaves $c_6, \dots, c_9$ unused, and collides on off-diagonal pairs such as $(1, 2)$ and $(2, 1)$. Consistent with the nine counter updates in lines 413–451 (ordered row-major across comparability rows and optimality columns: $c_1, c_2, c_3$ for Win, $c_4, c_5, c_6$ for Tie, $c_7, c_8, c_9$ for Lose), the row-major mapping is $k = 3(i - 1) + j$ (`3 * i + j` in 0-based `Fin 3` coordinates). Theorem `exists_literalLMatrixAlgorithm_ne_prasatulMatrix` (`Algorithm.lean`) exhibits a monotone one-trial finite search-space instance where `literalLMatrixAlgorithm` (using 0-based `i.val + j.val`, i.e., 1-based $k = i + j - 1$ indexing `c_1..c_9`) disagrees with `prasatulMatrix`, whereas `lMatrixAlgorithm` (using `3 * i.val + j.val`) equals `prasatulMatrix` (`lMatrixAlgorithm_eq_prasatulMatrix`).

4. **Notation notes in Preliminary Definitions (`bare_jrnl_main.tex:144, 208`)**
   - **Definition 4 (`line 141-145`)**: Prose defines $O$ as *"the optimal value of the finite search space or solution space of the objective function $f(x)$"*, while eq (144) writes $O = \arg\min_x f(x)$ (a minimizer rather than minimum value). Since Definition 8 (`line 196`) treats $O$ as a real threshold ($p_i \in [O, U_b]$), `optima` is formalized as $\min_{x \in S} f(x)$ (`Finset.univ.inf' Finset.univ_nonempty f`).
   - **Definition 10 (`line 208`)**: Prose writes *"between the universe best ($U_\sigma$) and universe worst ($U_w$)"*, whereas eq (210) writes $(U_\sigma, U_w]$ and `optimalityLevels.jpg` (`Fig. 1`) labels the left endpoint $U_\sigma$. The formalization follows eq (210) and `Fig. 1` (`optimalityLevel3`).

## Source & Attribution

- **Title**: *Prasatul Matrix: A Direct Comparison Approach for Analyzing Evolutionary Optimization Algorithms*
- **Author(s)**: Anupam Biswas
- **Copyright**: Copyright © 2022 Anupam Biswas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.00671 (`arXiv:2212.00671v1`); arXiv cs.NE (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Contents

Formalized from `bare_jrnl_main.tex` (`arXiv:2212.00671v1`), Sections 2–3:

1. **Universe Statistics & Partition Structure** ([`Defs.lean`](Papers/arxiv_2212_00671/Defs.lean)):
   - Minimum objective optima `optima` on a finite nonempty search space `S`.
   - Concatenated trial vector `universeVec` and nondecreasing ordered universe list `universeList` constructed on `Optimization.sortedVec`.
   - Universe Best `universeBest` ($U_b$), Universe Mean `universeMean` ($U_\sigma$, built on `ProbabilityTheory.sampleMean`), and Universe Worst `universeWorst` ($U_w$), together with the ordering $U_b \le U_\sigma \le U_w$.
   - Comparability levels `comparabilityLevel1..3` ($L_1^c, L_2^c, L_3^c$) and optimality levels `optimalityLevel1..3` ($L_1^o, L_2^o, L_3^o$), with pairwise disjointness and partition theorems.
   - Prasatul matrix `prasatulMatrix` ($\mathcal{L}_{ij} = |L_i^c \cap L_j^o|$ on `Matrix (Fin 3) (Fin 3) ℕ`), row/column/total conservation ($\sum_{i,j} \mathcal{L}_{ij} = n$), and the structural identity $\mathcal{L}_{31} = 0$.

2. **D-Scores & K-Scores** ([`Measures.lean`](Papers/arxiv_2212_00671/Measures.lean)):
   - Levelwise direct optimality (`dOptimalityLevel`), `directOptimality` ($DO = O_1 + 0.5\,O_2 - O_3$), levelwise direct comparability (`dComparabilityLevel`), `directComparability` ($DC = C_1 + 0.5\,C_2 - C_3$), and $C_3 = 0$.
   - Levelwise overall optimality (`kOptimalityLevel`), `overallOptimality` ($KO$), levelwise overall comparability (`kComparabilityLevel`), `overallComparability` ($KC$), and `overallTogether` ($KT$), together with unit-sum laws and expanded single-fraction identities.

3. **Range Bounds & Sharpness Witnesses** ([`Bounds.lean`](Papers/arxiv_2212_00671/Bounds.lean), [`Witnesses.lean`](Papers/arxiv_2212_00671/Witnesses.lean)):
   - `score_ranges_theorem`: $DO \in (-1, 1.5)$, $DC \in [0, 1.5) \subseteq (-1, 1.5)$, $KO, KC \in [-1, 1]$, and $KT \in [0, 1]$.
   - Impossibility of negative Direct Comparability (`not_exists_directComparability_lt_zero`).
   - Exact finite-search-space attainment witnesses (`exists_score_attainment_max`, `exists_score_attainment_min`), asymptotic tightness witnesses for the open endpoints $\inf DO = -1$, $\sup DO = 1.5$, $\sup DC = 1.5$, and a mixed `Fin 3` witness populating all three optimality levels (`exists_mixed_three_trial_witness`).

4. **$\mathcal{L}$-Matrix Algorithm & Formalization notes Counterexamples** ([`Algorithm.lean`](Papers/arxiv_2212_00671/Algorithm.lean)):
   - Single-pass `lMatrixStep`, `lMatrixCounters`, and `lMatrixAlgorithm`, counter conservation (`sum_lMatrixCounters`), and exact correctness `lMatrixAlgorithm_eq_prasatulMatrix`.
   - Compiling counterexamples on finite search spaces with monotone trial lists documenting the printed display/index discrepancies in Section 2.4 and Algorithm 1 (`exists_literalKTrace_gt_one`, `exists_literalLMatrixAlgorithm_ne_prasatulMatrix`).

5. **Multi-Algorithm Comparison & Ranking** ([`Ranking.lean`](Papers/arxiv_2212_00671/Ranking.lean)):
   - Section 3.1 multi-algorithm averages (`ADO`, `ADC`, `AKO`, `AKC`, `AKT`), Section 3.2.1 problem-wise ranking (`PDO`, `PDC`, `PKO`, `PKC`, `PKT`), and Section 3.2.2 overall ranking (`ODO`, `ODC`, `OKO`, `OKC`, `OKT`), together with hierarchical averaging identities and range-preservation theorems (`multiAlgorithm_score_ranges`, `problemWise_ranking_ranges`, `overall_ranking_ranges`).

**Scope boundary**: Sections 4–6 of the source paper describe empirical experiments on 25 CEC-2005 benchmark functions across 6 evolutionary optimization algorithms, empirical score tables, and Wilcoxon rank-sum test outcomes; those empirical evaluations contain no mathematical theorems or proofs and are outside the formal mathematical scope.
