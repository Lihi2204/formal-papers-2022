# On the Maximum Sigma Index of $k$-Cyclic Graphs (`arXiv:2207.04101`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Akbar Ali, Abeer M. Albalahi, Abdulaziz M. Alanazi, Akhlaq A. Bhatti, and Amjad E. Hamza, *On the Maximum Sigma Index of $k$-Cyclic Graphs* (`arXiv:2207.04101`, `28May22_SigmaIndex.tex`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems.

## Scope & Results

Every compiled definition, lemma, theorem, and corollary of `28May22_SigmaIndex.tex` is formalized on canonical `Mathlib` (`SimpleGraph`) and `PaperLib` (`SimpleGraph.sigmaIrregularity`, `SimpleGraph.firstZagrebIndex`) carriers inside `namespace Papers.arxiv_2207_04101`:

| Paper Item (`28May22_SigmaIndex.tex`) | Lean Declaration | Module |
|---|---|---|
| Connected $k$-cyclic graph (p. 1–2) | `IsConnectedKCyclic` | `Defs.lean` |
| Star plus isolated vertices $S_{m+1} \cup (n - m - 1)K_1$ | `starPlusIsolated` | `Defs.lean` |
| Extremal $k$-cyclic graph $H_{n,k}$ (L248, Fig. 1) | `extremalGraph` | `Defs.lean` |
| Lemma 1 (L141–147) | `lemma_sigma_upper_bound`, `lemma_sigma_upper_bound_eq_iff` | `SigmaBound.lean` |
| Lemma 2 (L209–211) | `lemma_maxDegree_eq_card_sub_one_of_isMax` | `MaxDegree.lean` |
| Lemma 3 (L240–246) | `lemma_firstZagrebIndex_upper_bound`, `lemma_firstZagrebIndex_upper_bound_eq_iff` (adjusted formulation), `lemma_firstZagrebIndex_counterexample`, `lemma_firstZagrebIndex_literal_eq_iff_false` | `ZagrebBound.lean` |
| Eq. (8) (L274) | `sigmaIrregularity_eq_of_universal_vertex` | `MainTheorem.lean` |
| Theorem 4 (L261–267) | `theorem_sigma_kCyclic_upper_bound`, `theorem_sigma_kCyclic_eq_iff` | `MainTheorem.lean` |
| Corollary 1 (L290–293) | `corollary_extremalGraph_unique_max`, `corollary_extremalGraph_unique_max_fin` | `MainTheorem.lean` |

### Formalization Note

In Lemma 3 (`28May22_SigmaIndex.tex:240-246`), the stated equality characterization for $M_1(G) = m(m + 1)$ ($1 \le m \le n - 1$) omits the $m = 3$ triangle case $K_3 \cup (n - 3)K_1$ (for $n \ge 4$). We formalize the counterexample (`lemma_firstZagrebIndex_counterexample`, `lemma_firstZagrebIndex_literal_eq_iff_false`) and the sharp repaired characterization (`lemma_firstZagrebIndex_upper_bound_eq_iff`). Theorem 4 and Corollary 1 are unaffected because $\sigma(K_3 \cup (n - 4)K_1) = 0 < 12 = 3(3 - 1)^2$. See [Formalization Notes](#formalization-notes) for full details.

## Module Structure

- `Papers/arxiv_2207_04101.lean` — Umbrella export.
- `Papers/arxiv_2207_04101/Defs.lean` — `IsConnectedKCyclic`, `starPlusIsolated`, `trianglePlusIsolated`, `extremalGraph` ($H_{n,k}$), exact degree/edge/index evaluations, and graph-isomorphism characterizations.
- `Papers/arxiv_2207_04101/SigmaBound.lean` — Proof of Lemma 1 by edge-deletion induction on $m$.
- `Papers/arxiv_2207_04101/MaxDegree.lean` — Proof of Lemma 2 via edge shifting (`shiftEdges`) and strict $\sigma$-improvement for $\Delta(G) < n - 1$.
- `Papers/arxiv_2207_04101/ZagrebBound.lean` — Proof of Lemma 3 (inequality, counterexample for $m = 3$, and sharp amended equality characterization).
- `Papers/arxiv_2207_04101/MainTheorem.lean` — Universal-vertex decomposition identity, exact value $\sigma(H_{n,k})$, Theorem 4, Corollary 1, and joint non-vacuity witness (`main_hypotheses_nonvacuous`).

## Formalization Notes

Source file: `28May22_SigmaIndex.tex` (`arXiv:2207.04101`).

### 1. Missing Equality Case in Lemma 3

- **Location**: Lemma 3, `28May22_SigmaIndex.tex:240-246` (`arXiv:2207.04101`).
- **Stated claim**: For any graph $G$ of order $n$ and size $m$ with $1 \le m \le n - 1$, $M_1(G) \le m(m + 1)$ with equality if and only if $G$ consists of the star $S_{m+1}$ together with $n - m - 1$ isolated vertices.
- **Note**: For every $n \ge 4$ and $m = 3$ (which satisfies $1 \le m \le n - 1$), the graph $G = K_3 \cup (n - 3)K_1$ has order $n$, size $m = 3$, and first Zagreb index
  $$M_1(K_3 \cup (n - 3)K_1) = 2^2 + 2^2 + 2^2 = 12 = 3(3 + 1),$$
  yet $K_3 \cup (n - 3)K_1$ is not isomorphic to $S_4 \cup (n - 4)K_1$ (its maximum degree is $2$, whereas $S_4 \cup (n - 4)K_1$ has a vertex of degree $3$).
- **Formalized counterexample & disproof**:
  - `Papers.arxiv_2207_04101.lemma_firstZagrebIndex_counterexample` (`Papers/arxiv_2207_04101/ZagrebBound.lean`) exhibits `trianglePlusIsolated n` for every $n \ge 4$.
  - `Papers.arxiv_2207_04101.lemma_firstZagrebIndex_literal_eq_iff_false` (`Papers/arxiv_2207_04101/ZagrebBound.lean`) provides a counterexample to the literal universal equivalence under standard Lean axioms.
- **Formalization**: For any finite simple graph $G$ of order $n$ and size $m$ with $1 \le m \le n - 1$, $M_1(G) = m(m + 1)$ holds if and only if either $G \simeq_g S_{m+1} \cup (n - m - 1)K_1$ or ($m = 3$ and $G \simeq_g K_3 \cup (n - 3)K_1$). Proved in `Papers.arxiv_2207_04101.lemma_firstZagrebIndex_upper_bound_eq_iff` (`Papers/arxiv_2207_04101/ZagrebBound.lean`).
- **Downstream impact**: None. In Theorem 4, equality requires both $M_1(G - v) = k(k + 1)$ and $\sigma(G - v) = k(k - 1)^2$ simultaneously; for $k = 3$ and $G - v \simeq_g K_3 \cup (n - 4)K_1$, $\sigma(G - v) = 0 < 12 = 3(3 - 1)^2$, so Lemma 1 already rules out the triangle case. Both Theorem 4 and Corollary 1 hold verbatim as stated.

## Source & Attribution

- **Title**: *On the Maximum Sigma Index of k-Cyclic Graphs*
- **Author(s)**: Akbar Ali, Abeer M. Albalahi, Abdulaziz M. Alanazi, Akhlaq A. Bhatti, Amjad E. Hamza
- **Copyright**: Copyright © 2022 Akbar Ali, Abeer M. Albalahi, Abdulaziz M. Alanazi, Akhlaq A. Bhatti, Amjad E. Hamza (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.04101 (`arXiv:2207.04101v1`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
