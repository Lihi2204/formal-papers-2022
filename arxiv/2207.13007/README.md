# Exact Counts of $C_{4}$s in Blow-Up Graphs (`arXiv:2207.13007v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of S. Y. Chan, K. Morgan, and J. Ugon, *Exact Counts of $C_{4}$s in Blow-Up Graphs* (`arXiv:2207.13007v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record factual discrepancies found in `main.tex` (`arXiv:2207.13007v1`, *Exact Counts of $C_{4}$s in Blow-Up Graphs* by S. Y. Chan, K. Morgan, and J. Ugon) during formalization.

1. **Theorem 1 displayed closed-form coefficients (`main.tex:229-231` vs. `main.tex:438`)**:
   - **Note**: The statement of Theorem 1 (`main.tex:230`) writes
     $$T_{N} = \frac{8 \times 4^{N}}{5670}\bigl(1280 \times 4^{3N} + 672 \times 4^{2N} + 105 \times 4^{N} - 713\bigr),$$
     whereas the derivation at the end of the proof (`main.tex:435-438`) obtains
     $$T_{N} = \frac{4^{N}}{5670}\bigl(10240 \times 4^{3N} - 5376 \times 4^{2N} + 840 \times 4^{N} - 34\bigr).$$
     At $N = 0$, the expression in `main.tex:230` evaluates to $\frac{8}{5670}(1280 + 672 + 105 - 713) = \frac{10752}{5670} \neq 1$, while $G_0 = C_4$ has $T_0 = 1$ induced $4$-cycle. (In addition, the recurrence display at `main.tex:236` writes $n > 0$ and $n = 0$ in place of $N > 0$ and $N = 0$, and the intermediate line `main.tex:403` writes $\frac{4^{N+i+1}}{6}$ instead of $4^{N+i+1}$ inside the first sum before simplifying to the exact expression in `main.tex:404`.)
   - **Formalization**: `Papers.arxiv_2207_13007.theorem1_cycleGraph_four` and `Papers.arxiv_2207_13007.theorem1_cycleGraph_four_rat` (`Papers/arxiv_2207_13007/CycleFour.lean`) prove the closed form derived at `main.tex:438`, and `Papers.arxiv_2207_13007.theorem1_statement_typo_counterexample` verifies that the expression in `main.tex:230` disagrees with the true count $T_0 = 1$ at $N = 0$.

2. **Theorem 2 displayed constant term (`main.tex:496-498` vs. `main.tex:608`)**:
   - **Note**: The statement of Theorem 2 (`main.tex:497`) writes
     $$T_{N} = \frac{5^{N}}{1240}\bigl(6300 \times 5^{3N} - 2945 \times 5^{2N} + 372 \times 5^{N} - 3877\bigr),$$
     whereas the derivation at the end of the proof (`main.tex:606-608`) obtains
     $$T_{N} = \frac{5^{N}}{1240}\bigl(6300 \times 5^{3N} - 2945 \times 5^{2N} + 372 \times 5^{N} - 7\bigr).$$
     At $N = 0$, the expression in `main.tex:497` evaluates to $\frac{1}{1240}(6300 - 2945 + 372 - 3877) = -\frac{150}{1240} \neq 3$, while $G_0 = \Theta_{2,2,2}$ has $T_0 = 3$ induced $4$-cycles. (In addition, the recurrence display at `main.tex:503` writes $n > 0$ and $n = 0$ in place of $N > 0$ and $N = 0$, and `main.tex:506` refers to $5^{N+1}$ vertices in $G_{N-1}$ in place of $5^N$.)
   - **Formalization**: `Papers.arxiv_2207_13007.theorem2_thetaTwoTwoTwo` and `Papers.arxiv_2207_13007.theorem2_thetaTwoTwoTwo_rat` (`Papers/arxiv_2207_13007/Theta222.lean`) prove the closed form derived at `main.tex:608`, and `Papers.arxiv_2207_13007.theorem2_statement_typo_counterexample` verifies that the expression in `main.tex:497` disagrees with the true count $T_0 = 3$ at $N = 0$.

3. **Informal arithmetic coordinate edge formula (`main.tex:192`)**:
   - **Note**: The prose remark at `main.tex:192` encodes the edges of $G_N$ on $\{0, 1, \ldots, n|V(G_{N-1})|-1\}$ as $\{\{u + i \times n^N, v + i \times n^N\} : i \in [0, n), \{u, v\} \in E(G_{N-1})\} \cup \{\{u + i \times n^N, v + i + j \times n^N\} \pmod{|V(G_N)|} : i, j \in [0, n), u, v \in V(G), i \circledast j\}$, where the cross-blob term has an extra $+ i$ in the second endpoint (`v + i + j \times n^N` instead of `v + j \times n^N`) and writes $u, v \in V(G)$ in place of $u, v \in V(G_{N-1})$.
   - **Formalization**: Definitions 1 and 2 (`main.tex:86-92`) and all proofs in the paper (`main.tex:199-611`) use the graph composition $G_N = G[G_{N-1}]$, which we formalize directly via `SimpleGraph.lexProd` (`Papers/arxiv_2207_13007/Basic.lean`), and `Papers.arxiv_2207_13007.coord_edge_formula_typo_counterexample` verifies for $G = C_4$ at $N = 1$ that the extra $+ i$ shift maps adjacent blobs $i = 3, j = 0$ ($u = 0, v = 1$) to endpoints in non-adjacent blobs $3$ and $1$.

## Source & Attribution

- **Title**: *Exact Counts of $C_{4}$s in Blow-Up Graphs*
- **Author(s)**: S. Y. Chan, K. Morgan, J. Ugon
- **Copyright**: Copyright © 2022 S. Y. Chan, K. Morgan, J. Ugon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.13007 (`arXiv:2207.13007v1`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

All definitions, lemmas, propositions, and theorems in `main.tex` (`arXiv:2207.13007v1`) are formalized inside `namespace Papers.arxiv_2207_13007` under standard Lean axioms:

- **Graph composition & nested blow-ups (`Basic.lean`, `LexProdCount.lean`)**:
  - Graph composition $G[H]$ is modeled via `SimpleGraph.lexProd` (`PaperLib.Combinatorics.FailedZeroForcing.Products`) and unlabeled induced subgraph counts via `SimpleGraph.inducedSubgraphCopyCount` (`PaperLib.Combinatorics.SimpleGraph.Kneser`).
  - `nestedBlowup G N` defines the level-$N$ nested blow-up $G_0 = G$, $G_{N+1} = G[G_N]$ (`Definition 1` and `Definition 2`, `main.tex:86-92`).
  - `card_edgeFinset_lexProd` and `nonEdgeCount_lexProd` establish the edge and non-edge formulas for $G[H]$.
  - `inducedCycleFourCount_lexProd` establishes the general decomposition of the number of unlabeled induced $4$-cycles in $G[H]$ across all four blob configurations:
    $$T(G[H]) = |V(G)|\, T(H) + T(G)\,|V(H)|^4 + P_3(G)\,m^c(H)\,|V(H)|^2 + |E(G)|\,m^c(H)^2.$$
- **Nested blow-up of $C_4$ (`CycleFour.lean`)**:
  - `nonEdgeCount_nestedBlowup_cycleGraph_four_sub`, `six_mul_nonEdgeCount_nestedBlowup_cycleGraph_four`, and `nonEdgeCount_nestedBlowup_cycleGraph_four_rat` prove **Lemma 1** (`main.tex:199-205`):
    $$m_N^c = \binom{4^{N+1}}{2} - 4^{N+1}\sum_{i=0}^{N} 4^i = \frac{4^{N+1}(4^{N+1}-1)}{6}.$$
  - `inducedCycleFourCount_nestedBlowup_cycleGraph_four_succ`, `theorem1_cycleGraph_four`, and `theorem1_cycleGraph_four_rat` prove the recurrence (`main.tex:236`) and the closed-form formula derived at the conclusion of the proof of **Theorem 1** (`main.tex:438`):
    $$T_N = \frac{4^N}{5670}\bigl(10240 \cdot 4^{3N} - 5376 \cdot 4^{2N} + 840 \cdot 4^N - 34\bigr).$$
    As documented in `## Formalization Notes`, the display equation in the statement of Theorem 1 (`main.tex:230`) contains typographical coefficients that differ from the formula proved at `main.tex:438` and fail at $N = 0$; `theorem1_statement_typo_counterexample` verifies that discrepancy at $N = 0$.
- **Nested blow-up of $\Theta_{2,2,2}$ (`Theta222.lean`)**:
  - $\Theta_{2,2,2}$ is modeled by `SimpleGraph.thetaGraph ![2, 2, 2]` (`PaperLib.Combinatorics.TotalMutualVisibility.ThetaGraph`) and proved isomorphic to $K_{2,3}$ via `thetaTwoTwoTwoIsoCompleteBipartite`.
  - `nonEdgeCount_nestedBlowup_thetaTwoTwoTwo_sum` and `nonEdgeCount_nestedBlowup_thetaTwoTwoTwo` prove **Lemma 2** (`main.tex:468-474`):
    $$m_N^c = 4 \cdot 5^N \sum_{i=0}^{N} 5^i = 5^N(5^{N+1}-1).$$
  - `inducedCycleFourCount_nestedBlowup_thetaTwoTwoTwo_succ`, `theorem2_thetaTwoTwoTwo`, and `theorem2_thetaTwoTwoTwo_rat` prove the recurrence (`main.tex:503`) and the closed-form formula derived at the conclusion of the proof of **Theorem 2** (`main.tex:608`):
    $$T_N = \frac{5^N}{1240}\bigl(6300 \cdot 5^{3N} - 2945 \cdot 5^{2N} + 372 \cdot 5^N - 7\bigr).$$
    As documented in `## Formalization Notes`, the display equation in the statement of Theorem 2 (`main.tex:497`) prints `-3877` in place of `-7` and fails at $N = 0$; `theorem2_statement_typo_counterexample` verifies that discrepancy at $N = 0$.

## Module Map

- `Papers/arxiv_2207_13007.lean`: Top-level module re-exporting all submodules.
- `Papers/arxiv_2207_13007/Basic.lean`: Nested blow-up definition, edge/non-edge formulas for `SimpleGraph.lexProd`, unlabeled induced $C_4$ and $P_3$ counts, and a discrepancy check for `main.tex:192`.
- `Papers/arxiv_2207_13007/LexProdCount.lean`: General decomposition theorem `inducedCycleFourCount_lexProd` for induced $C_4$s in `G.lexProd H`.
- `Papers/arxiv_2207_13007/CycleFour.lean`: Lemma 1, Theorem 1, and statement-formula discrepancy check for $G = C_4$.
- `Papers/arxiv_2207_13007/Theta222.lean`: Isomorphism $\Theta_{2,2,2} \simeq_g K_{2,3}$, Lemma 2, Theorem 2, and statement-formula discrepancy check for $G = \Theta_{2,2,2}$.
- `## Formalization Notes`: Summary of typographical discrepancies between displayed theorem statements and proved formulas in `arXiv:2207.13007v1`.
