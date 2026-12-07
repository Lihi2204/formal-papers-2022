# Arithmetic-Geometric Spectral Radii of Unicyclic Graphs (`arxiv-2205.04924`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

* Ruiling Zheng and Xian'an Jin, *"Arithmetic-Geometric spectral radii of Unicyclic graphs"*, `arXiv:2205.04924v1` (2022), https://arxiv.org/abs/2205.04924.

All definitions, lemmas, and theorems are formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) on canonical shared `SimpleGraph`, `Matrix`, and degree-weighted spectral carriers from `Mathlib`, `TauCeti`, and `PaperLib`.

## Overview of Formalized Results

Let $G$ be a finite simple graph on a vertex type $V$ of cardinality $n$, with vertex degrees $d_v$. The arithmetic-geometric matrix $A_{ag}(G)$ (`Papers.arxiv_2205_04924.agMatrix`) has $(u, v)$-entry $\frac{d_u + d_v}{2\sqrt{d_u d_v}}$ if $u \sim v$ and $0$ otherwise, and $\rho_{ag}(G)$ (`Papers.arxiv_2205_04924.agSpectralRadius`) denotes its spectral radius.

1. **Section 1 & Section 2 (`Papers/arxiv_2205_04924/Defs.lean`, `Papers/arxiv_2205_04924/Lemmas.lean`, `Papers/arxiv_2205_04924/Structure.lean`)**:
   - **Definitions & Introductory Bounds**: `agMatrix`, `agSpectralRadius`, `agCharpoly`, `randicMatrix`, `abcIndex`, `abcMatrix`, `firstZagrebIndex`, the candidate unicyclic graphs `unicyclicG1` ($G_1$), `unicyclicG2` ($G_2$), `unicyclicG3` ($G_3$), and `unicyclicU` ($U_{n,1}, \dots, U_{n,12}$), and the Zheng et al. upper bound `intro_zheng_agSpectralRadius_le` ($\rho_{ag}(G) \le \frac{1}{2}(\sqrt{n - 1} + \frac{1}{\sqrt{n - 1}})\sqrt{2m - n + 1}$).
   - **Lemma 2.1**: `lemma_2_1_realSpectralRadius_le_of_mulVec_le` and strict companion `realSpectralRadius_lt_of_mulVec_lt` ($M \ge 0, x > 0, M x \le k x \implies \rho(M) \le k$).
   - **Lemma 2.2**: `lemma_2_2_realSpectralRadius_mono` ($0 \le D \le B \implies \rho(D) \le \rho(B)$) and graph comparison `adjSpectralRadius_le_agSpectralRadius`.
   - **Lemma 2.3**: `lemma_2_3_two_le_adjSpectralRadius_of_isUnicyclic`, `lemma_2_3_adjSpectralRadius_eq_two_iff_nonempty_iso_cycleGraph`, `lemma_2_3_adjSpectralRadius_le_starPlusEdgeGraph`, `lemma_2_3_adjSpectralRadius_eq_starPlusEdgeGraph_iff_nonempty_iso`, and full combined statement `lemma_2_3_full`.

2. **Section 3 Degree-Vector & Candidate-Graph Lemmas (`Papers/arxiv_2205_04924/Lemmas.lean`, `Papers/arxiv_2205_04924/CandidateGraphs.lean`)**:
   - **Lemma 3.1**: `lemma_3_1_agMatrix_mulVec_sqrtDegreeVec_le` proving $(A_{ag}(G) X)_v \le \frac{d_v^2 + 2m - n + 1}{2\sqrt{d_v}}$ for $X = (\sqrt{d_{v_1}}, \dots, \sqrt{d_{v_n}})^T$ on any graph without isolated vertices.
   - **Lemma 3.2**: `lemma_3_2_i_agSpectralRadius_lt` ($8 \le n \le 15, \Delta \le n - 4 \implies \rho_{ag}(G) < \frac{n - 1.45}{2}$), `lemma_3_2_i_sharper_of_nine_le` ($9 \le n \le 15, \Delta \le n - 4 \implies \rho_{ag}(G) < \frac{n - 1.65}{2}$), `lemma_3_2_ii_agSpectralRadius_lt` ($16 \le n \le 21, \Delta \le n - 3 \implies \rho_{ag}(G) < \frac{n - 1.65}{2}$), and `lemma_3_2_iii_agSpectralRadius_lt` ($22 \le n, \Delta \le n - 3 \implies \rho_{ag}(G) < \frac{n - 1.75}{2}$).
   - **Lemma 3.3 and Source Discrepancy Note**:
     - `lemma_3_3_i_eight_to_ten` ($8 \le n \le 10$ literal bound), `errata_lemma_3_3_i_counterexample` (proving $\rho_{ag}(G_3) < \frac{n - 1.45}{2}$ for $11 \le n \le 15$, matching Table 1 of Appendix 1), and `lemma_3_3_i_repaired` (proving $\frac{n - 1.65}{2} < \rho_{ag}(G_3) < \rho_{ag}(G_1) < \rho_{ag}(G_2) < \frac{n - 1}{2}$ and $\frac{n - 1.45}{2} < \rho_{ag}(G_1)$ for all $8 \le n \le 15$; see `## Formalization Notes`).
     - `lemma_3_3_ii` ($16 \le n \le 21$: $\frac{n - 1.65}{2} < \rho_{ag}(G_3) < \rho_{ag}(G_2) < \rho_{ag}(G_1) < \frac{n - 1}{2}$).
     - `lemma_3_3_iii` ($n \ge 22$: $\frac{n - 1.75}{2} < \rho_{ag}(G_3) < \frac{n - 1.6}{2} < \rho_{ag}(G_2) < \frac{n - 1.5}{2} < \rho_{ag}(G_1) < \frac{n - 1}{2}$).
   - **Lemma 3.4**: `lemma_3_4_agSpectralRadius_starPlusEdgeGraph_bounds` ($\frac{n - 1}{2} < \rho_{ag}(S_n + e) < \frac{n}{2}$ for $n \ge 8$).

3. **Structural Classification, $\Delta \le n - 3$ Bounds, & Main Theorem (`Papers/arxiv_2205_04924/Structure.lean`, `Papers/arxiv_2205_04924/UpperBounds.lean`, `Papers/arxiv_2205_04924/MainTheorem.lean`)**:
   - Maximum-degree classification of unicyclic graphs of order $n \ge 5$: $\Delta = n - 1 \implies G \cong S_n + e$ (`nonempty_iso_starPlusEdgeGraph_of_maxDegree_eq_sub_one`) and $\Delta = n - 2 \implies G \cong G_1 \lor G \cong G_2 \lor G \cong G_3$ (`nonempty_iso_unicyclicG_of_maxDegree_eq_sub_two`).
   - Upper bounds for $\Delta \le n - 3$ across all $n \ge 5$ (`agSpectralRadius_lt_unicyclicG1_of_maxDegree_le_sub_three`, `agSpectralRadius_lt_unicyclicG3_of_maxDegree_le_sub_three`, `agSpectralRadius_lt_half_sub_one_point_four_five_of_maxDegree_le_sub_three`, and Table 2 bound `agSpectralRadius_unicyclicU_lt`).
   - **Theorem 3.1 (`theorem_3_1_smallest_agSpectralRadius`, `theorem_3_1_i_largest_four`, `theorem_3_1_ii_largest_four`, `theorem_3_1_iii_largest_four`, `theorem_3_1_main`)**: Among all unicyclic graphs of order $n \ge 5$, the cycle $C_n$ uniquely minimizes $\rho_{ag}(G)$ ($\rho_{ag}(C_n) = 2$), and the unique unicyclic graphs with the first four largest arithmetic-geometric spectral radii are:
     - (i) $S_n + e$, $G_2$, $G_3$, $G_1$ for $n \in \{5, 6, 7\}$;
     - (ii) $S_n + e$, $G_2$, $G_1$, $G_3$ for $8 \le n \le 15$;
     - (iii) $S_n + e$, $G_1$, $G_2$, $G_3$ for $n \ge 16$.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2205_04924/Defs.lean` | $A_{ag}(G)$, $\rho_{ag}(G)$, $\Phi(G, \rho)$, topological indices, candidate graphs $G_1, G_2, G_3$ and $U_{n,1..12}$, factor polynomials $g_1, g_2, g_3, t_1$ |
| `Papers/arxiv_2205_04924/Lemmas.lean` | Lemmas 2.1, 2.2, 2.3 (lower bound), Section 1 Zheng et al. bound, Lemma 3.1, and Lemma 3.2 |
| `Papers/arxiv_2205_04924/CandidateGraphs.lean` | Block eigenvector defect identities, Lemma 3.3 (counterexample for $11 \le n \le 15$, and adjusted formulation), and Lemma 3.4 |
| `Papers/arxiv_2205_04924/Structure.lean` | Maximum degree bounds $2 \le \Delta \le n - 1$, isomorphism classification for $\Delta = n - 1$ ($S_n + e$) and $\Delta = n - 2$ ($G_1, G_2, G_3$), and Lemma 2.3 (upper bound and full characterization) |
| `Papers/arxiv_2205_04924/UpperBounds.lean` | Spectral radius upper bounds for $\Delta \le n - 3$ across all $n \ge 5$ and Table 2 bounds for $U_{n,1}, \dots, U_{n,12}$ |
| `Papers/arxiv_2205_04924/MainTheorem.lean` | Theorem 3.1 (smallest and first four largest AG spectral radii of unicyclic graphs) and Section 4 Problem 4.2 bicyclic degree-sum identity |
| `Papers/arxiv_2205_04924.lean` | Top-level umbrella re-exporting all modules |

## Formalization Notes

**Paper**: Ruiling Zheng and Xian'an Jin, *"Arithmetic-Geometric spectral radii of Unicyclic graphs"*, `arXiv:2205.04924v1` (2022), https://arxiv.org/abs/2205.04924.

### 1. Lemma 3.3(i) (`Arithmetic-Geometric_spectral_radii_of_Unicyclic_graphs.tex:298`, `arXiv:2205.04924v1`)

In Lemma 3.3(i) (line 298), the paper states that for $8 \le n \le 15$:
$$\frac{n - 1.45}{2} < \rho_{ag}(G_3) < \rho_{ag}(G_1) < \rho_{ag}(G_2) < \frac{n - 1}{2}.$$

- **Ordering and upper bound**: The strict ordering and upper bound
  $$\rho_{ag}(G_3) < \rho_{ag}(G_1) < \rho_{ag}(G_2) < \frac{n - 1}{2}$$
  hold for all $8 \le n \le 15$, and the leftmost inequality $\frac{n - 1.45}{2} < \rho_{ag}(G_3)$ holds for $8 \le n \le 10$ (formalized in `Papers.arxiv_2205_04924.lemma_3_3_i_eight_to_ten`).
- **Threshold discrepancy for $11 \le n \le 15$**: For $11 \le n \le 15$, as already visible in Table 1 of Appendix 1 (`Arithmetic-Geometric_spectral_radii_of_Unicyclic_graphs.tex:603-607`), $\rho_{ag}(G_3)$ lies strictly between $\frac{n - 1.65}{2}$ and $\frac{n - 1.45}{2}$:
  - $n = 11$: $\frac{11 - 1.65}{2} = 4.675 < \rho_{ag}(G_3) \approx 4.7633 < 4.775 = \frac{11 - 1.45}{2} < \rho_{ag}(G_1) \approx 4.8087$;
  - $n = 12$: $\frac{12 - 1.65}{2} = 5.175 < \rho_{ag}(G_3) \approx 5.2440 < 5.275 = \frac{12 - 1.45}{2} < \rho_{ag}(G_1) \approx 5.2987$;
  - $n = 13$: $\frac{13 - 1.65}{2} = 5.675 < \rho_{ag}(G_3) \approx 5.7292 < 5.775 = \frac{13 - 1.45}{2} < \rho_{ag}(G_1) \approx 5.7913$;
  - $n = 14$: $\frac{14 - 1.65}{2} = 6.175 < \rho_{ag}(G_3) \approx 6.2174 < 6.275 = \frac{14 - 1.45}{2} < \rho_{ag}(G_1) \approx 6.2856$;
  - $n = 15$: $\frac{15 - 1.65}{2} = 6.675 < \rho_{ag}(G_3) \approx 6.7079 < 6.775 = \frac{15 - 1.45}{2} < \rho_{ag}(G_1) \approx 6.7812$.
- **Formalized counterexample and adjusted formulation**:
  - `Papers.arxiv_2205_04924.errata_lemma_3_3_i_counterexample` proves under standard Lean axioms that $\rho_{ag}(G_3) < \frac{n - 1.45}{2}$ for every $n \in \{11, 12, 13, 14, 15\}$.
  - `Papers.arxiv_2205_04924.lemma_3_3_i_repaired` proves the sharp amended statement across all $8 \le n \le 15$:
    $$\frac{n - 1.65}{2} < \rho_{ag}(G_3) < \rho_{ag}(G_1) < \rho_{ag}(G_2) < \frac{n - 1}{2} \quad \text{and} \quad \frac{n - 1.45}{2} < \rho_{ag}(G_1).$$
- **Downstream impact**: None. For $9 \le n \le 15$, every unicyclic graph $G$ with $\Delta \le n - 4$ already satisfies the sharper bound $\rho_{ag}(G) < \frac{n - 1.65}{2}$ (`Papers.arxiv_2205_04924.lemma_3_2_i_sharper_of_nine_le`), and every unicyclic graph $G$ of order $8 \le n \le 15$ with $\Delta \le n - 3$ satisfies $\rho_{ag}(G) < \rho_{ag}(G_3)$ (`Papers.arxiv_2205_04924.agSpectralRadius_lt_unicyclicG3_of_maxDegree_le_sub_three`). Consequently, Theorem 3.1(ii) holds as stated in the paper for all $8 \le n \le 15$.

## Source & Attribution

- **Title**: *Arithmetic-Geometric spectral radii of Unicyclic graphs*
- **Author(s)**: Ruiling Zheng, Xian'an Jin
- **Copyright**: Copyright © 2022 Ruiling Zheng, Xian'an Jin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.04924 (`arXiv:2205.04924v1`); arXiv math.SP
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
