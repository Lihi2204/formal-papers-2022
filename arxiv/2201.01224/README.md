# Formalization of `arXiv:2201.01224`

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Sharp bounds on the least eigenvalue of a graph determined from edge clique partitions* (`arXiv:2201.01224`).

## Source & Attribution

- **Title**: *Sharp bounds on the least eigenvalue of a graph determined from edge clique partitions*
- **Author(s)**: Domingos M. Cardoso, Inês Serôdio Costa, Rui Duarte
- **Copyright**: Copyright © 2023 Domingos M. Cardoso, Inês Serôdio Costa, Rui Duarte (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.01224 (`arXiv:2201.01224v4`); DOI: https://doi.org/10.1007/s10801-023-01247-1; Journal of Algebraic Combinatorics (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, theorems, corollaries, examples, and spectral benchmark computations in `main.tex` are formalized strictly inside `namespace Papers.arxiv_2201_01224` and proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s, no extra axioms, and no external axiomatized theorems.

Three minor source discrepancies in `main.tex` (the printed edge clique partition for $G_2$ in Section 5 at `main.tex:625`, a lower summation index in the proof of Theorem 4.3 at `main.tex:522`, and a narrative equation count phrase at `main.tex:410`) are documented with public standard-Lean-axiom counterexample theorems and repaired in [Formalization Notes](#formalization-notes); all downstream results remain valid and are proved in full.

## Module Map

### Paper Modules (`Papers.arxiv_2201_01224`)

| Module | Paper Section | Summary |
| :--- | :--- | :--- |
| [`Papers/arxiv_2201_01224.lean`](Papers/arxiv_2201_01224/) | Root export | Re-exports all ten paper modules |
| [`EdgeCliquePartition.lean`](Papers/arxiv_2201_01224/EdgeCliquePartition.lean) | Section 2 (`main.tex:91–117`) | Edge clique partitions (`IsEdgeCliquePartition`), equivalence with `SimpleGraph.IsEdgeDisjointCliqueDecomp`, graph content `edgeCliqueContent`, vertex/maximum clique degrees `ecpCliqueDegree` / `maxEcpCliqueDegree`, Remark 2.2 |
| [`EdgeCliquePartitionProperties.lean`](Papers/arxiv_2201_01224/EdgeCliquePartitionProperties.lean) | Section 2 (`main.tex:119–177`) | Example 2.3 (`ex1Graph`, `ex1ECP`), complete graphs (`trivialTopECP`), degree bound `m_G(P) ≤ Δ(G)`, and unique ECP / content / clique degree on trees (`SimpleGraph.IsTree`) |
| [`MatchingDouble.lean`](Papers/arxiv_2201_01224/MatchingDouble.lean) | Section 2 (`main.tex:179–203`) | Matching double `matchingDouble G π`, lifted ECP `matchingDoubleECP`, permutation-independent content formula `C(G_{k+1}) = 2 C(G_k) + |V|`, iterated families, and Theorem 2.5 (`exists_connected_supergraph_maxEcpCliqueDegree_eq`) |
| [`GeneralizedLineGraphs.lean`](Papers/arxiv_2201_01224/GeneralizedLineGraphs.lean) | Section 3 (`main.tex:273–275`) | Generalized line graphs `generalizedLineGraph H a`, root-system `-2` bound, `IsGeneralizedLineGraph`, `IsExceptionalGraph`, and the Petersen graph separation witness (`adjMinEigenvalue = -2` and not a generalized line graph) |
| [`LeastEigenvalueBounds.lean`](Papers/arxiv_2201_01224/LeastEigenvalueBounds.lean) | Section 3 (`main.tex:208–275`) | Theorem 3.1 (`Main_result_1`), Hoffman content bound `-μ ≤ C(G)`, eigenspace characterization, Corollary 3.4, clique-degree-`1` completeness, strict inequality on `ex1Graph`, and generalized-line vs. exceptional dichotomy |
| [`TightECPBounds.lean`](Papers/arxiv_2201_01224/TightECPBounds.lean) | Section 3 (`main.tex:278–333`) | Tight ECP predicate `IsTightECP`, Corollary 3.5 (`Main_result_2`) induced-subgraph upper bound and equality criteria, and Figure 2 non-necessity counterexample (`fig2Graph`) |
| [`QueensGraphECP.lean`](Papers/arxiv_2201_01224/QueensGraphECP.lean) | Sections 4.1–4.2 (`main.tex:334–408`, Table 1) | Queen-line ECP `queensSquareECP n`, Corollary 4.2 (`mem_eigenspace_neg_four_queenGraph_iff`), and Theorem 4.1 (`-4` membership and `adjMinEigenvalue = -4` for `n ≥ 4`), transported to `queenGraphFin n` |
| [`QueensGraphMultiplicity.lean`](Papers/arxiv_2201_01224/QueensGraphMultiplicity.lean) | Section 4.2 (`main.tex:409–531`, Table 2) | Shifted-`X₄` family `queensEigenvecFamily`, Table 2 `n = 5` check, lexicographic linear independence, coordinate determination, Theorem 4.3 (`finrank` & `eigenvalueMultiplicity` `= (n - 3)^2` and basis), `queenGraphFin` transport, and `6n - 9` linear-system rank (`main.tex:522` and `410` errata witnesses) |
| [`MatchingFamilies.lean`](Papers/arxiv_2201_01224/MatchingFamilies.lean) | Section 5 (`main.tex:591–627`, `733–737`) | General matching-double attainment under `X`-preserving permutations (`matchingDoubleSignVec`, `iteratedMatchingSignVec`), `σ(G) ± 1` spectrum and integral-graph preservation for `π = id`, and 4th-moment non-cospectrality criterion |
| [`MatchingFamilyBenchmarks.lean`](Papers/arxiv_2201_01224/MatchingFamilyBenchmarks.lean) | Section 5 (`main.tex:534–737`, Figs. 3–4) | Figure 3 graph `fig3Graph` (content `4`, tight ECP, exact spectrum, and `fig3DoubleG3`), Figure 4 graphs `fig4GraphG2` and `fig4GraphG3`, non-cospectrality, and `main.tex:625` disproofs + sharp repair `fig4TightECP` |

### Shared Library Prerequisites Used

* `PaperLib.Combinatorics.SpectralGraph.LeastEigenvalueExt` (supporting spectral-minimum theory for `SimpleGraph.adjMinEigenvalue`, induced subgraph interlacing, and Rayleigh quotient bounds) alongside `PaperLib.Combinatorics.SpectralGraph.BridgeSpectrum`, `PaperLib.Combinatorics.TrianglePacking.CliqueDecomposition`, `PaperLib.Combinatorics.WeightedSpectrum.MatrixEnergy`, `PaperLib.Combinatorics.Chessboard.{Basic,QueenLines}`, and `PaperLib.Combinatorics.GraphMinor.Subdivision.Subcubic`.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2201_01224'
lake exe axioms --module 'Papers.arxiv_2201_01224'
```

## Formalization Notes

Formalization notes for Domingos M. Cardoso, Inês Serôdio Costa, and Rui Duarte, *Sharp bounds on the least eigenvalue of a graph determined from edge clique partitions* (`arXiv:2201.01224`, DOI `10.1007/s10801-023-01247-1`), covering `main.tex`. All witness theorems, counterexamples, and repaired claims below are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### Summary

No main theorem, proposition, or corollary of the paper fails; all results remain sound and are proved in full. Three localized statement/formula discrepancies in `main.tex` required explicit counterexample witnesses and sharp repairs during formalization:

1. **Printed ECP for $G_2$ in Figure 4 (`main.tex:625`, Section 5)** — printed partition is not a valid ECP and a single-edge typo fix fails tightness; repaired with a `4`-part tight content decomposition (`Papers.arxiv_2201_01224.fig4TightECP`).
2. **Lower summation index in Step 2 of Theorem 4.3 (`main.tex:522`, Section 4.2)** — `i = 2` omits `i = 1` in the expression for $x_{(n-1,n-1)}$; proved in corrected form (`i = 1` to `n - 2`) with explicit `n = 4` counterexample to the literal `i = 2` formula.
3. **Equation count phrasing before Theorem 4.3 (`main.tex:410`, Section 4.2)** — writes "`6n` linear equations" one line after "`6n-2` linear equations" (`main.tex:409`).

---

### 1. Printed ECP for $G_2$ in Section 5 (`main.tex:625`)

- **Source text (`main.tex:625`)**: In item (ii) of Section 5, the paper writes (with vertex labels `1..6`, matching `0..5` in `Fin 6`):
  $$P = \{\{12, 13, 35\}, \{24\}, \{34, 35, 45\}, \{36\}, \{15, 16, 56\}\}.$$
- **Discrepancy**:
  1. Literally as printed (`Papers.arxiv_2201_01224.fig4LiteralTextECP`), $P$ is not an edge clique partition of $G_2$ (`Papers.arxiv_2201_01224.not_isEdgeCliquePartition_fig4LiteralTextECP`): `{12, 13, 35}` does not form the edge set of a clique in $G_2$ (vertices `2` and `5` are non-adjacent in $G_2$), edge `35` appears in two parts (`{12, 13, 35}` and `{34, 35, 45}`), and edge `23` is omitted.
  2. Correcting the obvious single-edge typo `{12, 13, 35}` to `{12, 13, 23}` yields a valid edge clique partition $P_{\mathrm{naive}}$ (`Papers.arxiv_2201_01224.fig4NaiveRepairedECP`, `isEdgeCliquePartition_fig4NaiveRepairedECP`), but vertex `3` (`2 : Fin 6`) belongs to three parts (`{12, 13, 23}`, `{34, 35, 45}`, and `{36}`), giving $m_3(P_{\mathrm{naive}}) = 3$ (`ecpCliqueDegree_fig4NaiveRepairedECP_two`) and $m_{G_2}(P_{\mathrm{naive}}) = 3$ (`maxEcpCliqueDegree_fig4NaiveRepairedECP`). Consequently, $X^T = (1, -1, 0, 1, -1, 0)$ violates Theorem 3.1(2)(b) (`fig4Vec_not_tight_for_naiveRepairedECP`: $X_1 = 1 \neq 0$ while $m_1(P_{\mathrm{naive}}) = 2 \neq 3$), and $P_{\mathrm{naive}}$ is not tight (`not_isTightECP_fig4NaiveRepairedECP`).
- **Sharp repair (`Papers/arxiv_2201_01224/MatchingFamilyBenchmarks.lean`)**: Using the `4`-part partition (`fig4TightECP`) formed by the $K_4$ on `{1, 3, 5, 6}`, the $K_3$ on `{2, 3, 4}`, `{12}`, and `{45}` gives a valid tight content decomposition of $G_2$ (`edgeCliqueContent_fig4GraphG2`, `isContentDecomp_fig4TightECP`, `isTightECP_fig4TightECP`) with $m_{G_2}(P) = 2$ (`maxEcpCliqueDegree_fig4TightECP`) witnessed by $X^T = (1, -1, 0, 1, -1, 0)$ (`fig4Vec`), recovering $\lambda_{\min}(G_2) = -2$ (`adjMinEigenvalue_fig4GraphG2`), $\lambda_{\min}(G_3) = -3$ (`adjMinEigenvalue_fig4GraphG3`), and non-cospectrality $\sigma(G_3) \neq \sigma(G_2) \pm 1$ (`spectrumMultiset_fig4GraphG3_ne_pm_one`).

---

### 2. Summation Index for $x_{(n-1,n-1)}$ in Proof of Theorem 4.3 (`main.tex:522`)

- **Source text (`main.tex:522`)**: Within Step 2 of the dimension upper bound for Theorem 4.3, the paper prints
  $$x_{(n-1,n-1)} = -\sum_{i=2}^{n-2} x_{(i,n-1)} - x_{(n,n-1)}.$$
- **Discrepancy**: The lower limit omits $i = 1$; for $X_4 \in \mathcal{E}_{\mathcal{Q}(4)}(-4)$ (`queensX4_mem_eigenspace`), $x_{(1,3)} = -1 \neq 0$, so $x_{(3,3)} = 0$ whereas $-\sum_{i=2}^2 x_{(i,3)} - x_{(4,3)} = 0 - 1 = -1$ (`Papers.arxiv_2201_01224.queensX4_sub_one_sub_one_ne_sum_from_two`).
- **Repair (`Papers/arxiv_2201_01224/QueensGraphMultiplicity.lean`)**: The column-$(n-1)$ sum equation `\ref{nessuf_1}` yields the corrected identity $x_{(n-1,n-1)} = -\sum_{i=1}^{n-2} x_{(i,n-1)} - x_{(n,n-1)}$ (`boardExtend_sub_one_sub_one_eq`). Because $x_{(1,n-1)}$ is already determined in the first formula of Step 2 (`main.tex:519`), $[n] \times \{n-1, n\} \subseteq S$ and Theorem 4.3 (`finrank_eigenspace_neg_four_queenGraph`, `eigenvalueMultiplicity_neg_four_queenGraph`) hold unconditionally.

---

### 3. Equation Count Phrasing (`main.tex:410`)

- **Source text (`main.tex:409–410`)**: Line `main.tex:409` refers to "the system of $6n-2$ linear equations \ref{nessuf_1}--\ref{nessuf_4}", while line `main.tex:410` writes "the rank of the coefficient matrix of the system of $6n$ linear equations \ref{nessuf_1}--\ref{nessuf_4} is $6n - 9$ (since $n^2 - 6n + 9 = (n-3)^2$)".
- **Formalization note (`Papers/arxiv_2201_01224/QueensGraphMultiplicity.lean`)**: Counting `\ref{nessuf_1}`–`\ref{nessuf_4}` explicitly gives $n + n + (2n - 3) + (2n - 3) + 4 = 6n - 2$ equations for $n \ge 2$ (`queensLineSystem_equation_count`, `finrank_queensLineSystem_codomain`), rather than $6n$; the rank $6n - 9$ (`finrank_range_queensLineSystemMap`) and corank $n^2 - (6n - 9) = (n - 3)^2$ remain exact.
