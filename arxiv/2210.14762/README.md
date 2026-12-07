# On Word-Representability of Simplified de Bruijn Graphs (`arXiv:2210.14762`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Anthony V. Petyuk, *On word-representability of simplified de Bruijn
graphs* (`arXiv:2210.14762`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) on the canonical shared `PaperLib` carriers
`deBruijnGraph`, `SimpleGraph.IsWordRepresentable`, `SimpleGraph.SemiTransitivelyOrientable`,
`Digraph.IsSemiTransitiveOrientationOf`, and `SimpleGraph.wheelGraph`.

## Source & Attribution

- **Title**: *On word-representability of simplified de Bruijn graphs*
- **Author(s)**: Anthony V. Petyuk
- **Copyright**: Copyright © 2022 Anthony V. Petyuk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.14762 (`arXiv:2210.14762v2`); arXiv math.CO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

All theorems and lemmas in the paper (Sections 1–3 and the 100-line Appendix proof) are proved
under standard Lean axioms, and the two open statements in Section 4 are recorded as `Prop`
definitions:

| Paper Item | Lean Declaration (`Papers.arxiv_2210_14762`) | Status |
| --- | --- | --- |
| Def. $S(n, k)$ (§1.2) | `simplifiedDeBruijnGraph` (`= deBruijnGraph (Fin k) n`) | Defined |
| Theorem 1 (`key-thm`, [HKP16]) | `theorem_wordRepresentable_iff_semiTransitive` | Proved |
| Theorem 2 (`3-col`, [HKP16]) | `theorem_threeColorable_wordRepresentable` | Proved |
| $W_5$ non-word-representability (§1.1, §3) | `not_isWordRepresentable_wheelGraph_five` | Proved |
| Theorem 3 (§2): $S(n, 2)$ word-representable ($n \ge 1$) | `theorem_binary_wordRepresentable` | Proved |
| Figure 1 (§3): $W_5 \hookrightarrow_g S(2, 3)$ | `wheelFiveEmbeddingS23` | Proved |
| Theorem 4 (§3): $S(2, k)$ non-word-representable ($k \ge 3$) | `theorem_S2k_not_wordRepresentable` | Proved |
| Lemma 6 (`lemma`, [KP]) | `lemma_nonCliqueCycle_orientation_forward`, `_backward` | Proved |
| Lemma 7 (`appendix2`, [KS]) | `lemma_exists_semiTransitive_with_source` | Proved |
| Figure 2 (§3): $S \hookrightarrow_g S(3, 3)$ | `graphSEmbeddingS33` | Proved |
| Appendix 100-line refutation of $S$ | `RefutationTree.sound`, `checkTree_appendixRefutationTree`, `theorem_S_not_wordRepresentable` | Proved |
| Theorem 5 (`S3k-thm`, §3): $S(3, k)$ non-word-representable ($k \ge 3$) | `theorem_S3k_not_wordRepresentable` | Proved |
| Conjecture 1 (§4, open) | `conjecture_nonWordRepresentable` | Stated (`Prop`) |
| Problem 1 (§4, open) | `problem_minimalInducedSubgraph` | Stated (`Prop`) |

## Module Structure

- `Papers/arxiv_2210_14762.lean`: Root umbrella re-exporting all modules below.
- `Papers/arxiv_2210_14762/Defs.lean`: `simplifiedDeBruijnGraph n k` and induced-subgraph
  monotonicity `simplifiedDeBruijnGraphEmbedding` ($S(n, k) \hookrightarrow_g S(n, k')$ for
  $k \le k'$).
- `Papers/arxiv_2210_14762/SemiTransitive.lean`: Theorems 1–2 (`key-thm`, `3-col`), Lemmas 6–7
  (`lemma`, `appendix2`), and non-word-representability of odd wheels $W_{2m+1}$ ($m \ge 2$), in
  particular $W_5$.
- `Papers/arxiv_2210_14762/Binary.lean`: Section 2 Red/Blue/Green 3-coloring `binaryColoring` and
  Theorem 3 (`theorem_binary_wordRepresentable`).
- `Papers/arxiv_2210_14762/NonWordRepS2.lean`: Figure 1 embedding `wheelFiveEmbeddingS23` and
  Theorem 4 (`theorem_S2k_not_wordRepresentable`).
- `Papers/arxiv_2210_14762/SubgraphS33.lean`: Figure 2 17-vertex subgraph `graphS`, embedding
  `graphSEmbeddingS33`, and sound refutation-tree checker `RefutationTree.sound`.
- `Papers/arxiv_2210_14762/AppendixCert.lean`: Faithful 1-to-1 encoding `appendixRefutationTree`
  of the 100-line Appendix proof and its kernel verification `checkTree_appendixRefutationTree`.
- `Papers/arxiv_2210_14762/NonWordRepS3.lean`: Non-word-representability of $S$, $S(3, 3)$, and
  Theorem 5 ($S(3, k)$ for $k \ge 3$), together with Conjecture 1 and Problem 1.
