# Maxima of the $Q$-index: Graphs with no $K_{1,t}$-minor (`arXiv:2202.09569v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yanting Zhang and Zhenzhen Lou, *"Maxima of the $Q$-index: Graphs with no $K_{1,t}$-minor"* (`arXiv:2202.09569v1`, *Linear Algebra and its Applications*, DOI `10.1016/j.laa.2022.08.004`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Maxima of the Q-index: Graphs with no K1,t-minor*
- **Author(s)**: Yanting Zhang, Zhenzhen Lou
- **Copyright**: Copyright © 2022 Yanting Zhang, Zhenzhen Lou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.09569 (`arXiv:2202.09569v1`); DOI: https://doi.org/10.1016/j.laa.2022.08.004; *Linear Algebra and its Applications*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Overview

The formalization covers every compiled definition, preliminary spectral lemma (Lemmas 2.1–2.6), structural lemma (Lemmas 3.1–3.9, including Lemma 3.5'), and main extremal characterization (**Theorem 1.5**, repaired) in `main.tex` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). A commented-out `Theorem 1.6` mentioned in the commented-out Concluding Remark (`main.tex:762-766`) is outside the compiled paper and not formalized.

**Repaired Theorem 1.5 (`Papers.arxiv_2202_09569.exists_iso_extremal_of_starMinorFree`, `Papers.arxiv_2202_09569.signlessLapSpectralRadius_le_extremal_and_eq_iff`)**:
For integers $t \ge 3$ and $n \ge t + 1$, let $G$ be a connected $n$-vertex $K_{1,t}$-minor-free simple graph maximizing the signless Laplacian spectral radius $q_1(G)$. Then:

1. **Small order, $n = t + 1$ even**: $G \cong K_n \setminus \frac{n}{2} K_{1,1}$ (`completeMinusMatching n`).
2. **Small order, $n = t + 1$ odd ($n \ge 5$)**: $G \cong K_n \setminus \bigl(K_{1,2} \sqcup \frac{n - 3}{2} K_{1,1}\bigr)$ (`completeMinusStarAndMatching n`).
3. **Large order, $n \ge t + 2$**: $G \cong S^{n - t}(K_t)$ (`subdividedCompleteGraph t n`, obtained from $K_t$ by subdividing one edge $n - t$ times).

Two statement discrepancies in `main.tex` are documented in [Formalization Notes](#formalization-notes) and witnessed by formal counterexample theorems:
- For odd $n = t + 1 \ge 5$, the graph $K_n \setminus \lfloor n/2 \rfloor K_{1,1}$ stated in `main.tex:129, 342` contains a vertex of degree $n - 1 = t$ and is therefore not $K_{1,t}$-minor free (`Papers.arxiv_2202_09569.erratum_odd_small_completeMinusMatching_not_starMinorFree`); the quotient-matrix calculation at `main.tex:297-302` uniquely determines `completeMinusStarAndMatching n`.
- The statement of Theorem 1.5 (`main.tex:124-133`) omits the standing connectedness hypothesis explicitly imposed in Section 3 (`main.tex:190`), and `main.tex:125` prints `n = t + 1` where `n ≥ t + 1` is intended; without connectedness, $K_t \sqcup \overline{K}_{n - t}$ is $K_{1,t}$-minor free and attains the global maximum $2t - 2$ for every $t \ge 3$, $n \ge t + 1$ (`Papers.arxiv_2202_09569.erratum_connectedness_required_for_theorem15`).

## Module Map

- **`Papers/arxiv_2202_09569/Defs.lean`**: `IsStarMinorFree`, `neighborBoundary`, boundary characterization of $K_{1,t}$-minor freeness, and canonical graph families (`completeMinusEdge`, `doublePendantComplete`, `completeMinusMatching`, `completeMinusStarAndMatching`, `subdividedCompleteGraph`) with connectedness and $K_{1,t}$-minor-freeness proofs.
- **`Papers/arxiv_2202_09569/Prelims.lean`**: Instantiations of Lemmas 2.1–2.6, exact closed-form $q_1(K_n - e)$ (Lemma 2.3), equitable-partition cubic characteristic polynomial `doublePendantCharpoly` for $q_1(G_n^e)$ (Lemma 2.4), and lower bounds for Lemma 3.1.
- **`Papers/arxiv_2202_09569/ExtremalBase.lean`**: Canonical graph-transport bridges, Lemma 3.1, Perron-maximum apex partition (`outerVerts`, `nearApexA0`, `nearApexA1`, `secondNbrs`), Lemmas 3.2–3.3, and outer path-component decomposition.
- **`Papers/arxiv_2202_09569/SmallOrder.lean`**: Lemma 3.4 (`n = t + 1`), regular characterization for even `n`, quotient-matrix cubic monotonicity and uniqueness of `completeMinusStarAndMatching n` for odd `n`.
- **`Papers/arxiv_2202_09569/LargeOrderBounds.lean`**: Lemma 3.5 (`merrisMax_degree_eq`, `exists_merrisMax_degree_eq`), Merris contradiction bounds, edge-addition and edge-rotation helpers (`addSingleEdge`, `rotateEdges_mem_A1_spectral_lt`).
- **`Papers/arxiv_2202_09569/OuterPathHelpers.lean`**: Outer component connectivity and boundary-cardinality splitting helpers for `n ≥ t + 2`.
- **`Papers/arxiv_2202_09569/Lemma35Prime.lean`**: Lemma 3.5' (`two_le_card_secondNbrs`: `2 ≤ |N²(u*)| ≤ |A₁|`).
- **`Papers/arxiv_2202_09569/Lemma36Cases.lean`**: Edge-rotation contradiction branches (`t = 4` and `t ≥ 5`) for Lemma 3.6.
- **`Papers/arxiv_2202_09569/LargeOrderLemmas.lean`**: Lemma 3.6 (`card_neighborFinset_inter_outerVerts_eq_one_of_mem_nearApexA1`: $d_B(v) = 1$ for all $v \in A_1$).
- **`Papers/arxiv_2202_09569/LargeOrderStructure.lean`**: Refinement $A_1 = A_{10} \sqcup A_{11}$ (`nearApexA10`, `nearApexA11`) and Lemmas 3.7–3.9.
- **`Papers/arxiv_2202_09569/LargeOrderCaseA11Two.lean`**: Case 1 (`|A₁₁| = 2`) contradiction when `3 ≤ |A₁|`.
- **`Papers/arxiv_2202_09569/LargeOrderCaseTwo.lean`**: Isomorphism to `subdividedCompleteGraph t n` when `|A₁| = 2`.
- **`Papers/arxiv_2202_09569/LargeOrderCaseA11LeOne.lean`**: Case 2 (`|A₁₁| ≤ 1`) contradiction when `3 ≤ |A₁|`.
- **`Papers/arxiv_2202_09569/MainTheorem.lean`**: Repaired Theorem 1.5 (`exists_iso_subdividedCompleteGraph_of_extremal`, `exists_iso_extremal_of_starMinorFree`), existence and equality characterization (`signlessLapSpectralRadius_le_extremal_and_eq_iff`), joint non-vacuity witnesses (`nonvacuity_even_small`, `nonvacuity_odd_small`, `nonvacuity_large_order`), and counterexample theorems for the two statement discrepancies in Theorem 1.5.
- **`PaperLib/Combinatorics/SpectralGraph/SignlessLaplacianOperations.lean`**: Reusable spectral graph theory library module providing Lemma 2.1 (`SimpleGraph.signlessLapSpectralRadius_le_two_mul_maxDegree`, `SimpleGraph.Connected.signlessLapSpectralRadius_eq_two_mul_maxDegree_iff`), quadratic edge-perturbation criteria, Lemma 2.6 (`SimpleGraph.Connected.signlessLapSpectralRadius_lt_rotateEdges`), and non-triviality/sharpness witnesses.

## Source-to-Lean Correspondence

| Paper Item | Source Location | Lean Declaration(s) |
| :--- | :--- | :--- |
| $K_{1,t}$-minor-free, $S^{n-t}(K_t)$ | `main.tex:70, 88-93` | `IsStarMinorFree`, `subdividedCompleteGraph`, `isStarMinorFree_subdividedCompleteGraph` |
| Theorem 1.5 (repaired) | `main.tex:124-133, 290-344, 643-760` | `exists_iso_extremal_of_starMinorFree`, `signlessLapSpectralRadius_le_extremal_and_eq_iff`, `exists_iso_subdividedCompleteGraph_of_extremal`, `exists_iso_completeMinusMatching_of_extremal_even`, `exists_iso_completeMinusStarAndMatching_of_extremal_odd` |
| Lemma 2.1 | `main.tex:151-157` | `SimpleGraph.signlessLapSpectralRadius_le_two_mul_maxDegree`, `SimpleGraph.Connected.signlessLapSpectralRadius_eq_two_mul_maxDegree_iff` |
| Lemma 2.2 | `main.tex:159-161` | `SimpleGraph.Connected.signlessLapSpectralRadius_lt_of_lt_right`, `SimpleGraph.Connected.signlessLapSpectralRadius_lt_of_hom_injective_of_not_iso` |
| Lemma 2.3 | `main.tex:163-168` | `completeMinusEdge`, `completeMinusEdge_signlessLapSpectralRadius` |
| Lemma 2.4 | `main.tex:170-175` | `doublePendantComplete`, `doublePendantCharpoly`, `isGreatest_isRoot_doublePendantCharpoly_signlessLapSpectralRadius` |
| Lemma 2.5 | `main.tex:177-183` | `SimpleGraph.Connected.signlessLapSpectralRadius_le_sup'_merris`, `SimpleGraph.Connected.signlessLapSpectralRadius_eq_sup'_merris_iff` |
| Lemma 2.6 | `main.tex:185-187` | `SimpleGraph.Connected.signlessLapSpectralRadius_lt_rotateEdges` |
| Lemma 3.1 | `main.tex:195-228` | `two_mul_sub_three_lt_signlessLapSpectralRadius`, `signlessLapSpectralRadius_le_two_mul_sub_two`, `doublePendant_bound_lt_signlessLapSpectralRadius` |
| Lemma 3.2 | `main.tex:230-240` | `card_neighborFinset_perronMax_eq`, `degree_le_sub_one_of_isStarMinorFree` |
| Lemma 3.3 | `main.tex:244-259` | `card_neighborFinset_inter_outerVerts_eq_zero_of_mem_A0`, `card_neighborFinset_inter_outerVerts_le_one_of_mem_A`, `card_neighborFinset_inter_outerVerts_le_two` |
| Lemma 3.4 | `main.tex:261-288` | `neighborFinset_outer_eq_nearApexA1_of_small`, `card_filter_adj_eq_sub_three_of_mem_nearApexA1_of_small` |
| Lemma 3.5 | `main.tex:360-372` | `merrisMax_degree_eq`, `exists_merrisMax_degree_eq` |
| Lemma 3.5' | `main.tex:374-459` | `two_le_card_secondNbrs` |
| Lemma 3.6 | `main.tex:461-548` | `card_neighborFinset_inter_outerVerts_eq_one_of_mem_nearApexA1` |
| Lemma 3.7 | `main.tex:552-568` | `isClique_nearApexA10`, `card_filter_not_adj_nearApexA11_eq_one` |
| Lemma 3.8 | `main.tex:570-623` | `card_nearApexA11_le_two` |
| Lemma 3.9 | `main.tex:625-641` | `le_eigenvector_unique_nonNbr_of_mem_nearApexA10` |

## Building & Checking

```bash
lake build
lake exe axioms --module Papers.arxiv_2202_09569
lake exe runLinter --no-build
```

## Formalization Notes

This note records the two mathematical discrepancies identified while formalizing Yanting Zhang and Zhenzhen Lou, *"Maxima of the $Q$-index: Graphs with no $K_{1,t}$-minor"* (`main.tex`, `arXiv:2202.09569v1`), together with their formal counterexamples and sharp repairs proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Extremal Graph for Odd $n = t + 1 \ge 5$ (`main.tex:129, 342`)

- **Source statement**: Theorem 1.5 (`main.tex:129`) and the conclusion of its $n = t + 1$ proof (`main.tex:342`) identify the extremal graph for odd $n = t + 1$ as $K_n \setminus \lfloor n/2 \rfloor K_{1,1}$ (written $K_n \setminus \frac{n - 1}{2} K_{1,1}$ at `main.tex:342`).
- **Discrepancy**: When $n \ge 5$ is odd ($t = n - 1 \ge 4$ even), removing $\frac{n - 1}{2}$ pairwise disjoint edges from $K_n$ leaves a vertex incident to none of the removed edges. That vertex has degree $n - 1 = t$, so $K_n \setminus \frac{n - 1}{2} K_{1,1}$ contains $K_{1,t}$ as a spanning star subgraph and is therefore not $K_{1,t}$-minor free.
- **Root cause & sharp repair**: The paper's own equitable-quotient analysis (`main.tex:297-302`, `342`) establishes $|A_1| = t - 2$ and $|A_0| = 1$ around a Perron-maximum vertex $u^*$ and unique outer vertex $w$. Both $u^*$ and the unique vertex $a_0 \in A_0$ are adjacent to all of $A_1$ and to each other, while neither is adjacent to $w$, and $G^*[A_1] \cong K_{t - 2} \setminus \frac{t - 2}{2} K_{1,1}$. Consequently, the edges absent from $K_n$ are the star $K_{1,2} = \{w u^*, w a_0\}$ together with the matching $\frac{n - 3}{2} K_{1,1}$ on $A_1$, giving
  $$G^* \cong K_n \setminus \bigl(K_{1,2} \sqcup \tfrac{n - 3}{2} K_{1,1}\bigr).$$
- **Formalized counterexample and repair**:
  - `Papers.arxiv_2202_09569.erratum_odd_small_completeMinusMatching_not_starMinorFree` (`Papers/arxiv_2202_09569/MainTheorem.lean`): proves for every odd $n \ge 5$ that `completeMinusMatching n` is connected yet fails `IsStarMinorFree (n - 1)`, no connected `K_{1,n-1}`-minor-free Q-index maximizer can be isomorphic to `completeMinusMatching n`, and `completeMinusStarAndMatching n` is the unique connected maximizer.
  - `Papers.arxiv_2202_09569.exists_iso_completeMinusStarAndMatching_of_extremal_odd` (`Papers/arxiv_2202_09569/SmallOrder.lean`), `Papers.arxiv_2202_09569.completeMinusStarAndMatching_isExtremal`, and `Papers.arxiv_2202_09569.exists_iso_extremal_of_starMinorFree` (`Papers/arxiv_2202_09569/MainTheorem.lean`).

### 2. Missing Connectedness Hypothesis in Theorem 1.5 (`main.tex:124-133` vs `main.tex:190`)

- **Source statement**: Theorem 1.5 (`main.tex:124-133`) reads: *"Let $t \ge 3$, and $G^*$ be a $K_{1,t}$-minor free graph of order $n = t + 1$ with the maximum $Q$-index..."*, omitting connectedness (and printing $n = t + 1$ in place of $n \ge t + 1$, whereas the second branch covers $n \ge t + 2$ and Section 3 at `main.tex:190` states *"among all $n$-vertex connected $K_{1,t}$-minor free graphs, where $t \ge 3$ and $n \ge t + 1$"*).
- **Discrepancy**: Without the connectedness assumption, for every $t \ge 3$ and $n \ge t + 1$, the disconnected graph $K_t \sqcup \overline{K}_{n - t}$ has order $n$, is $K_{1,t}$-minor free (every connected induced vertex subset lies either inside $K_t$ with boundary size $\le t - 1$, or is a single isolated vertex with empty boundary), and satisfies $q_1(K_t \sqcup \overline{K}_{n - t}) = q_1(K_t) = 2t - 2$. By Lemma 2.1 (`q_1(G) \le 2\Delta(G) \le 2t - 2`), $K_t \sqcup \overline{K}_{n - t}$ attains the global maximum $Q$-index over all (not necessarily connected) $n$-vertex $K_{1,t}$-minor-free graphs, yet is disconnected and non-isomorphic to all three connected extremal families.
- **Formalized counterexample and repair**:
  - `Papers.arxiv_2202_09569.erratum_connectedness_required_for_theorem15` (`Papers/arxiv_2202_09569/MainTheorem.lean`): proves for all $t \ge 3$ and $n \ge t + 1$ that `completeGraph (Fin t) ⊕g (⊥ : SimpleGraph (Fin (n - t)))` has order $n$, is `IsStarMinorFree t`, is disconnected, attains $q_1 = 2t - 2$, bounds $q_1(G') \le 2t - 2$ for every `IsStarMinorFree t` graph `G'` of order $n$ (connected or not), and is not isomorphic to `completeMinusMatching n`, `completeMinusStarAndMatching n`, or `subdividedCompleteGraph t n`.
  - `Papers.arxiv_2202_09569.exists_iso_extremal_of_starMinorFree` and `Papers.arxiv_2202_09569.signlessLapSpectralRadius_le_extremal_and_eq_iff` (`Papers/arxiv_2202_09569/MainTheorem.lean`): incorporate the standing `G.Connected` hypothesis (`main.tex:190`) and `t + 1 ≤ n`.

### 3. Minor Typographical Notes in Proofs

- **`main.tex:125`**: Prints `of order n = t + 1` in the theorem text while branching on `n = t + 1` and `n \ge t + 2` immediately below (`main.tex:129-130`) and setting `n \ge t + 1` in `main.tex:190`. Formalized with `t + 1 ≤ n`.
- **`main.tex:308`**: Writes $t \ge 4$ when $|A_1|$ is even and $n = t + 1$ is odd (valid since $n \ge 5$ odd forces $t = n - 1 \ge 4$ even; formalized with `5 ≤ n` and `Odd n`).
- **`main.tex:390, 395`**: In the proof of Lemma 3.5', the edge added between $v_1$ and the endpoint of the pendant path $P = w_0 w_1 \cdots w_{n - t - 1}$ (`main.tex:388`) is written $v_1 w_{n - t + 1}$; the actual terminal vertex of $P$ is $w_{n - t - 1}$, which is used in `Papers.arxiv_2202_09569.two_le_card_secondNbrs` (`Papers/arxiv_2202_09569/Lemma35Prime.lean`).
- **`main.tex:762-766`**: The commented-out Concluding Remark mentions `Theorem 1.6` (not present in the compiled paper).
