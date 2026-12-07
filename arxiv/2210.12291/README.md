# Rainbow Connection for Complete Multipartite Graphs (`arXiv:2210.12291`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Igor Araujo, Kareem Benaissa, Richard Bi, Sean English, Shengan Wu, and
Pai Zheng, *Rainbow Connection for Complete Multipartite Graphs*, `arXiv:2210.12291` (*Involve* 18
(2025), 755–766, DOI `10.2140/involve.2025.18.755`).

## Source & Attribution

- **Title**: *Rainbow Connection for Complete Multipartite Graphs*
- **Author(s)**: Igor Araujo, Kareem Benaissa, Richard Bi, Sean English, Shengan Wu, Pai Zheng
- **Copyright**: Copyright © 2023 Igor Araujo, Kareem Benaissa, Richard Bi, Sean English, Shengan Wu, Pai Zheng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.12291 (`arXiv:2210.12291v2`); DOI: https://doi.org/10.2140/involve.2025.18.755; Involve 18 (2025) 755-766 (Rank #128)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, explicit edge-coloring construction, lemma, and theorem of `arXiv:2210.12291` is
formalized inside `namespace Papers.arxiv_2210_12291` on canonical `Mathlib` and `PaperLib`
carriers (`SimpleGraph`, `SimpleGraph.completeBipartiteGraph`,
`SimpleGraph.completeMultipartiteGraph`, `SimpleGraph.EdgeLabeling`,
`SimpleGraph.IsRainbowKConnectedColoring`, and `SimpleGraph.rainbowKConnectionNumber`), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external
megatheorems or unproved hypotheses.

## Module Overview

- `PaperLib/Combinatorics/EdgeColoring/RainbowConnectivity.lean`: General paper-independent
  theory of rainbow $k$-connected edge colorings and the rainbow $k$-connection number
  $\mathrm{rc}_k(G)$ (`SimpleGraph.rainbowKConnectionNumber`), short rainbow walk constructors,
  internal-disjointness criteria, Menger vertex-connectivity characterization, bipartite parity
  lower bound, and small-graph evaluations.
- `Papers/arxiv_2210_12291/UpperBound.lean`: Section 2 bipartite $4$-coloring upper bound
  $\mathrm{rc}_k(K_{a, b}) \le 4$ for $a, b \ge 2k$ (Lemma 2.1,
  `rainbowKConnectionNumber_completeBipartiteGraph_le_four`) and the $t$-partite $3$-coloring
  construction $c_{t, K}$ (Construction 2.2, `multipartiteConstructionColoring`).
- `Papers/arxiv_2210_12291/MultipartiteUpper.lean`: Section 2 rainbow $k$-connectivity upper bounds
  $\mathrm{rc}_k(K_{a_1, \dots, a_t}) \le 3$ for odd $t \ge 3$ (Lemma 2.3,
  `rainbowKConnectionNumber_completeMultipartiteGraph_le_three_of_odd_of_mono`) and even $t \ge 4$
  (Lemma 2.4, `rainbowKConnectionNumber_completeMultipartiteGraph_le_three_of_even_of_mono`), plus
  the unified $t \ge 3$ bound (`rainbowKConnectionNumber_completeMultipartiteGraph_le_three`).
- `Papers/arxiv_2210_12291/LowerBound.lean`: Section 3 pigeonhole lower bounds
  $\mathrm{rc}_k(K_{s, m}) \ge 5$ for $s \le 2k - 1, m \ge 4^s + 1$ (Lemma 3.1,
  `five_le_rainbowKConnectionNumber_completeBipartiteGraph`) and
  $\mathrm{rc}_k(K_{m, s_1, \dots, s_{t-1}}) \ge 4$ for $t \ge 3$,
  $s_i \le \lceil 2k / (t - 1) \rceil - 1$, and $m \ge 3^{\sum s_i} + 1$ (Lemma 3.2,
  `four_le_rainbowKConnectionNumber_completeMultipartiteGraph`).
- `Papers/arxiv_2210_12291/Threshold.lean`: Section 1 minimum part-size threshold $f(k, t)$
  (Definition 1.1, `multipartiteRainbowThreshold`) and its exact evaluation
  $f(k, t) = \lceil 2k / (t - 1) \rceil$ for all $k, t \ge 2$ (Theorem 1.2,
  `multipartiteRainbowThreshold_eq`, `isLeast_isMultipartiteRainbowThresholdBound`, and
  `isLeast_pos_partSize_threshold`).
- `Papers/arxiv_2210_12291/LowConnectionAdd.lean`: Section 4 part-size increment theorem
  $\mathrm{rc}_2(K_{n_1, n_2, \dots, n_t}) = 2 \implies
  \mathrm{rc}_2(K_{n_1 + 1, n_2 + 1, n_3, \dots, n_t}) = 2$ for $t \ge 3$ (Theorem 4.1,
  `rainbowKConnectionNumber_completeMultipartiteGraph_add_one_add_one`).
- `Papers/arxiv_2210_12291/LowConnectionTripartite.lean`: Section 4 exact evaluations
  $\mathrm{rc}_2(K_{m, n, n}) = 2$ for $n \ge 2$ and $1 \le m \le 4^{\lfloor n / 2 \rfloor}$
  (Theorem 4.2, `rainbowKConnectionNumber_completeMultipartiteGraph_three_eq_two`) and
  $\mathrm{rc}_2(K_{2, 4, 16}) = 2$ (Theorem 4.3,
  `rainbowKConnectionNumber_completeMultipartiteGraph_two_four_sixteen`).
- `Papers/arxiv_2210_12291.lean`: Top-level umbrella module re-exporting all modules of the paper.
