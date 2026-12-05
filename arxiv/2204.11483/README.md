# Formalization of `arXiv:2204.11483`

## Formalization Notes

1. **Diagonal Block of the Quotient Laplacian $L_\pi$ (`conference_101719.tex`, line 154)**
   - **Compiled source statement**: In Section IV.B (line 154), the diagonal block $(L_\pi)_{ii}$ of the quotient Laplacian $L_\pi$ of $G/\pi$ is written as
     $$(L_\pi)_{ii} = \sum_{v_j \in V(G/\pi)} d(V_i, V_j),$$
     summing over all cells $v_j \in V(G/\pi)$, including $j = i$.
   - **Note**: For any vertex $r \in V_i$, the $(r, i)$-block of $L P_\pi$ equals
     $$(L P_\pi)_{r, i} = d_r - \sum_{t \in V_i,\, t \neq r} \mathcal{A}_{rt} = \sum_{c = 1}^s d(V_i, V_c) - d(V_i, V_i) = \sum_{c \neq i} d(V_i, V_c),$$
     whereas $(P_\pi L_\pi^{\mathrm{lit}})_{r, i} = \sum_{c = 1}^s d(V_i, V_c)$. Thus $L P_\pi = P_\pi L_\pi^{\mathrm{lit}}$ holds if and only if every cell has zero intra-cell weight sum ($d(V_i, V_i) = 0$), matching Definition 2 (line 148), which defines edge weights on $G/\pi$ only for $i \neq j$.
   - **Formalization & counterexample**: `quotientLaplacian` (`Papers/arxiv_2204_11483/Defs.lean`) uses the loopless quotient Laplacian $(G/\pi).\mathrm{laplacianMatrix}$ with diagonal block $\sum_{j \neq i} d(V_i, V_j)$, for which `laplacianMatrix_mul_charMatrix_eq` (`Papers/arxiv_2204_11483/EquitableQuotient.lean`) proves $L P_\pi = P_\pi L_\pi$ unconditionally for every equitable partition. Both `laplacianMatrix_mul_charMatrix_eq_literal_iff` and the concrete two-vertex complete graph $K_2$ single-cell counterexample `exists_literal_quotientLaplacian_counterexample` are formalized in `Papers/arxiv_2204_11483/EquitableQuotient.lean`.

2. **Leader Singleton / Column-Inclusion Condition in Lemma 3 and Theorem 1 (`conference_101719.tex`, lines 181--202)**
   - **Compiled source statement**: Lemma 3 states $\mathcal{W}_{jn} \subseteq \mathrm{im}(P_{\pi j})$ for any equitable partition $\pi_j$, and its proof (line 185) explicitly uses that every column of the leader input matrix $M$ is also a column of $P_{\pi j}$ ($\mathrm{im}(M) \subseteq \mathrm{im}(P_{\pi j})$).
   - **Formalization note**: In standard multi-agent equitable-partition control theory, each leader node forms a singleton cell of $\pi_j$ (so that every column of $M$ coincides with a column of $P_{\pi j}$, proved in `leaderInputMatrix_col_eq_charMatrix_col`). Both `controllableSubspace_le_range_charMatrix_of_range_le` (assuming only $\mathrm{im}(M) \subseteq \mathrm{im}(P_\pi)$) and `controllableSubspace_le_range_charMatrix` (assuming every leader is a singleton cell of $\pi$) are formalized in `Papers/arxiv_2204_11483/ControllabilityBounds.lean`.

## Source & Attribution

- **Title**: *Estimation of Strong Structural Controllable Subspace of Network: Equitable Partition Method*
- **Author(s)**: Lanhao Zhao
- **Copyright**: Copyright © 2022 Lanhao Zhao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.11483 (`arXiv:2204.11483`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Map

This formalization covers all definitions, examples, lemmas, theorems, and structural duality/invariance analyses in `arXiv:2204.11483` (`conference_101719.tex`, lines 1--241) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- `Papers/arxiv_2204_11483/Defs.lean`: Matrix-weighted graphs $G = (V, E, \mathcal{A})$, neighbor sets, matrix-weighted degrees, block Laplacian $L = D - \mathcal{A}$, graph partitions $\pi$ and block characteristic matrices $P(\pi)$ (including Example 1), leader input matrices $M$, Kalman controllable subspaces $\mathcal{W} = \langle L \mid M \rangle$, admissible weight families, the strong structural controllable subspace $\mathcal{W}' = \bigcap_w \mathcal{W}_w$, equitable partitions (Definition 1), and quotient graphs $G/\pi$ and quotient Laplacians $L_\pi$ (Definition 2).
- `Papers/arxiv_2204_11483/EquitableQuotient.lean`: Quotient Laplacian block formulas, Lemma 2 ($L P_\pi = P_\pi L_\pi$ and $L$-invariance of $\mathrm{im}(P_\pi)$), verification of the diagonal convention in $L_\pi$ (see `## Formalization Notes`), the four-node diamond equitable partition characterization from Figure 1, sub-cell coarsening inclusions, and exact rank/dimension formulas $\dim_K \mathrm{im}(P_\pi) = k d$.
- `Papers/arxiv_2204_11483/ControllabilityBounds.lean`: Scalar-weighted network embedding (Remark 1), minimal $L$-invariant subspace characterization of $\mathcal{W}$, Lemma 1 (intersection monotonicity for $\mathcal{W}'$), Lemma 3 ($\mathcal{W} \subseteq \mathrm{im}(P_\pi)$ under equitable partitions with singleton leaders), Theorem 1 ($\mathcal{W}' \subseteq \mathrm{im}(P_{\pi_{jm}})$ and minimal-cell dimension bounds $\dim \mathcal{W}' \le k d$), non-controllability when $k < |V|$, the tight-bound invariance property (every singleton cell node is invariantly controllable across all admissible weights), and a non-vacuous four-node diamond network witness.
- `Papers/arxiv_2204_11483/ObservabilityDuality.lean`: Kalman controllability--observability duality between Systems (2) and (3), graph-transpose Laplacian identities for weight-balanced and symmetric undirected matrix-weighted graphs, strong structural observability, equivalence with strong structural controllability on symmetric undirected and weight-balanced families, and equitable-partition lower bounds on the unobservable subspace dimension.
- `Papers/arxiv_2204_11483.lean`: Top-level module re-exporting all submodules above.
