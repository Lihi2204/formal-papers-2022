# The $m$-bipartite Ramsey number of the $K_{2,2}$ versus $K_{6,6}$ (`arXiv:2202.13167`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yaser Rowshan, *"The $m$-bipartite Ramsey number of the $K_{2,2}$ versus $K_{6,6}$"* (`arXiv:2202.13167`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *The $m$-bipartite Ramsey number of the $K_{2,2}$ versus $K_{6,6}$*
- **Author(s)**: Yaser Rowshan
- **Copyright**: Copyright © 2022 Yaser Rowshan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.13167 (`arXiv:2202.13167v1`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

For bipartite graphs $G_1, \dots, G_n$ and a natural number $m$, the $m$-bipartite Ramsey number $BR_m(G_1, \dots, G_n)$ is formalized in `ℕ∞` as the infimum of all $b : \mathbb{N}$ such that every $n$-coloring of the edges of the complete bipartite graph $K_{m,b}$ (`completeBipartiteGraph (Fin m) (Fin b)`) contains a monochromatic copy (`⊑`) of $G_i$ in color $i$ for some $i$, taking value `⊤` precisely when no such finite $b$ exists.

Every definition, Section 1 background theorem, lemma, structural claim, extremal lower-bound construction, and main theorem in `BI.tex` is formalized in `namespace Papers.arxiv_2202_13167` and proved under standard Lean axioms, with no external axioms or conditional hypotheses:

- **Main Theorem (Theorem 1.4, `mBipartiteRamseyNumber₂_k22_k66`)**: For every $m \le 8$,
  $$BR_m(K_{2,2}, K_{6,6}) = \begin{cases} \top & \text{if } m \le 6, \\ 57 & \text{if } m = 7, \\ 45 & \text{if } m = 8. \end{cases}$$
- **Section 1 Background Results**: Direct combinatorial proofs of the three cited background evaluations for $m \le 8$:
  - $BR_m(K_{2,2}, K_{3,3}) = \top$ ($m \le 3$), $15$ ($m = 4$), $12$ ($m \in \{5, 6\}$), $9$ ($m \in \{7, 8\}$) (`mBipartiteRamseyNumber₂_k22_k33`).
  - $BR_m(K_{3,3}, K_{3,3}) = \top$ ($m \le 4$), $41$ ($m \in \{5, 6\}$), $29$ ($m \in \{7, 8\}$) (`mBipartiteRamseyNumber₂_k33_k33`).
  - $BR_m(K_{2,2}, K_{5,5}) = \top$ ($m \le 5$), $40$ ($m = 6$), $30$ ($m \in \{7, 8\}$) (`mBipartiteRamseyNumber₂_k22_k55`).
- **Sharpness and Balanced Bipartite Ramsey Corollaries**: Star double-counting at $m = 9$ proves $BR_9(K_{2,2}, K_{6,6}) \le 43 < 45 = BR_8(K_{2,2}, K_{6,6})$ (`mBipartiteRamseyNumber₂_nine_lt_eight_k22_k66`), confirming sharpness of the $m \le 8$ regime, and yields $9 \le BR(K_{2,2}, K_{6,6}) \le 43$ for the balanced bipartite Ramsey number (`nine_le_bipartiteRamseyNumber₂_k22_k66`, `bipartiteRamseyNumber₂_k22_k66_le_fortythree`).

## Section-to-Module Mapping

| Module | `BI.tex` Location | Key Formalized Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2202_13167/Defs.lean` | Abstract, §1 (lines 96–106, 163), §2 Lemma 2.1 (lines 168–172), Theorem 2.2 (lines 174–179) | `bipartiteRamseyNumber`, `bipartiteRamseyNumber₂`, `mBipartiteRamseyNumber`, `mBipartiteRamseyNumber₂`, `IsTwoColorableTo`, `bipartiteCompl`, `bipartiteSubgraph`, `leftNeighborFinset`, `rightNeighborFinset`, `maxDegreeLeft`, `maxDegreeRight`, Zarankiewicz star-counting bounds, `k22_or_k66_bipartiteCompl_of_maxDegreeLeft_ge_twelve`, `mBipartiteRamseyNumber₂_k22_k66_eq_top_of_le_six` |
| `Papers/arxiv_2202_13167/PriorBounds.lean` | §1 Theorems 1.1–1.3 (lines 107–147) | `mBipartiteRamseyNumber₂_k22_k33`, `mBipartiteRamseyNumber₂_k33_k33`, `mBipartiteRamseyNumber₂_k22_k55` (and individual evaluations for each $m \le 8$) |
| `Papers/arxiv_2202_13167/Seven.lean` | §2 Theorem 2.3 (lines 181–222) and Claims 2.4–2.6 | $K_{7,56}$ lower-bound construction (`isTwoColorableTo_completeBipartiteGraph_seven_fiftysix`), Claims 2.4–2.6 (`k66_bipartiteCompl_of_seven_fiftyseven_maxDegreeLeft_eq_nine`, `k66_bipartiteCompl_of_seven_fiftyseven_maxDegreeLeft_eq_ten`, `k66_bipartiteCompl_of_seven_card_eleven_disj_or_eq`), $K_{7,57}$ upper bound (`isEdgeRamsey₂_completeBipartiteGraph_seven_fiftyseven`), `mBipartiteRamseyNumber₂_seven_k22_k66` |
| `Papers/arxiv_2202_13167/Eight.lean` | §2 Theorem 2.7 (lines 224–331) and Claims 2.8–2.15 | Explicit $9$-regular $K_{8,44}$ construction (`eightFortyfourGraph`, `isTwoColorableTo_completeBipartiteGraph_eight_fortyfour`), Claims 2.8–2.15, $K_{8,45}$ upper bound (`isEdgeRamsey₂_completeBipartiteGraph_eight_fortyfive`), `mBipartiteRamseyNumber₂_eight_k22_k66` |
| `Papers/arxiv_2202_13167/Main.lean` | §1 Main Theorem 1.4 (lines 149–161) and §2 proof (lines 335–337) | `mBipartiteRamseyNumber₂_k22_k66`, `mBipartiteRamseyNumber₂_k66_k22`, `mBipartiteRamseyNumber_k22_k66`, $m = 9$ sharpness (`mBipartiteRamseyNumber₂_nine_k22_k66_le`, `mBipartiteRamseyNumber₂_nine_lt_eight_k22_k66`), and balanced bounds (`seven_le_bipartiteRamseyNumber₂_k22_k66`, `nine_le_bipartiteRamseyNumber₂_k22_k66`, `bipartiteRamseyNumber₂_k22_k66_le_fortyfive`, `bipartiteRamseyNumber₂_k22_k66_le_fortythree`) |
| `Papers/arxiv_2202_13167.lean` | Paper umbrella | Re-exports all modules of `Papers.arxiv_2202_13167` |

## Formalization Notes

- **Theorem 1.1 (`mBipartiteRamseyNumber₂_k22_k33`)**: The prose header in `BI.tex` (line 108) writes "Let $m \ge 2$", whereas the displayed piecewise formula specifies values for $2 \le m \le 8$ (does not exist for $m \in \{2, 3\}$; $15$ for $m = 4$; $12$ for $m \in \{5, 6\}$; $9$ for $m \in \{7, 8\}$). The formalization proves every displayed branch and extends the `⊤` branch uniformly to all $m \le 3$ (covering all $m \le 8$).
- **Theorem 1.2 (`mBipartiteRamseyNumber₂_k33_k33`)**: The prose header in `BI.tex` (line 123) writes "For each $m \in \{1, 2, \dots, 9\}$", whereas the displayed piecewise formula specifies values for $2 \le m \le 8$ (does not exist for $m \in \{2, 3, 4\}$; $41$ for $m \in \{5, 6\}$; $29$ for $m \in \{7, 8\}$). The formalization proves every displayed branch and extends the `⊤` branch uniformly to all $m \le 4$ (covering all $m \le 8$).
