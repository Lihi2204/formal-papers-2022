# Graph Coloring as a Measure of Network Vulnerability (`arXiv:2212.01284v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free formalization in Lean 4 under standard Lean axioms (`propext`,
`Classical.choice`, and `Quot.sound`) of *Graph Coloring as a Measure of Network Vulnerability* by
Grace Mulry, Mia DeStefano, Mason Nakamura, Rodrigo Rios, and Nathan Shank
(`arXiv:2212.01284v1`), with all declarations isolated inside `Papers.arxiv_2212_01284`.

## Formalization Notes

Statement discrepancies and boundary notes identified when formalizing `arXiv:2212.01284v1`
(`GraphColorV1.tex`), together with machine-checked
counterexamples on `SimpleGraph.pathGraph` and amended statements in Lean 4 (all inside
`Papers.arxiv_2212_01284`).

### 1. Boundary value in mixed chromatic number removal for paths (Theorem 2.15)

- **Source location**: `GraphColorV1.tex`, Section 2.3, Theorem 2.15
  (lines 429–444, `arXiv:2212.01284v1`).
- **Note**: For $k = 1$ and $0 \le j \le \lfloor n / 2 \rfloor$, the theorem states
  $\chi_j^k(P_n) = n - 1 - 2j$, and Case 2 of the proof writes $0 = n - 1 - 2j$ when
  $j = \lfloor n / 2 \rfloor$. That equality holds when $n$ is odd ($n = 2m + 1, j = m$), whereas
  when $n \ge 2$ is even and $j = n / 2$ (for example $n = 4, j = 2$), integer subtraction gives
  $n - 1 - 2j = -1$, while deleting the $n / 2$ odd-indexed vertices removes all $n - 1$ edges so
  the parameter equals $0$.
- **Lean counterexample**: Verified on `SimpleGraph.pathGraph 4` in
  `Papers.arxiv_2212_01284.chromaticMixedRemoval_pathGraph_four_counterexample`
  (`Papers/arxiv-2212.01284/PathsChromaticNumber.lean`): for
  $n = 4, k = 1, j = 2 \le \lfloor 4 / 2 \rfloor$,
  `(chromaticMixedRemoval (pathGraph 4) 1 2 : ℤ) = 0 ≠ (4 : ℤ) - 1 - 2 * 2 = -1`.
- **Amended formalization**: `chromaticMixedRemoval_pathGraph` and
  `chromaticMixedRemoval_pathGraph_int` explicitly separate the boundary `n ≤ 2 * j`
  (equivalently `n = 2 * j` under `j ≤ n / 2`), returning `0` whenever `2 ≤ k ∨ n ≤ 2 * j` and
  `n - 1 - 2 * j` when `k = 1 ∧ 2 * j < n`.

### 2. Overlapping piecewise cases in mixed chromatic index removal for paths (Theorem 3.13)

- **Source location**: `GraphColorV1.tex`, Section 3.3, Theorem 3.13
  (lines 672–687, `arXiv:2212.01284v1`).
- **Note**: The piecewise display gives $\lambda_j^k(P_n) = \lfloor (n - 3j - 1) / 2 \rfloor$
  under the condition "if $k = 1$" and $0$ under "if $k \ge 2$ or $n \le 3j + 2$". These two case
  guards overlap when $k = 1$ and $n \le 3j + 2$. In that overlap, the proof correctly shows
  $\lambda_j^1(P_n) = 0$, whereas the first branch's integer formula evaluates to $-1$ when
  $n = 3j$ (for example $n = 6, k = 1, j = 2 \le \lfloor 6 / 2 \rfloor$, where
  $\lfloor (6 - 6 - 1) / 2 \rfloor = -1$).
- **Lean counterexample**: Verified on `SimpleGraph.pathGraph 6` in
  `Papers.arxiv_2212_01284.chromaticIndexMixedRemoval_pathGraph_six_counterexample`
  (`Papers/arxiv-2212.01284/PathsChromaticIndex.lean`): for
  $n = 6, k = 1, j = 2 \le \lfloor 6 / 2 \rfloor$,
  `(chromaticIndexMixedRemoval (pathGraph 6) 1 2 : ℤ) = 0 ≠ ((6 : ℤ) - 3 * 2 - 1) / 2 = -1`
  (Euclidean division $\lfloor -1/2 \rfloor = -1$).
- **Amended formalization**: `chromaticIndexMixedRemoval_pathGraph` and
  `chromaticIndexMixedRemoval_pathGraph_int` make the cases mutually exclusive:
  `0` when `2 ≤ k ∨ n ≤ 3 * j + 2`, and `(n - 3 * j - 1) / 2` when `k = 1 ∧ 3 * j + 2 < n`.

### Minor typographical notes (formalized under standard intent)

- In Section 2.2 (Theorem 2.11, line 373), the statement reads "If $C_n$ is a path graph"
  where "cycle graph" is intended (`chromaticVertexRemoval_cycleGraph`).
- In Section 3.1 (Theorem 3.5, line 547), the hypothesis reads $k \le n$ while the
  displayed second branch is written $k < n$ alongside $k \ge n$;
  `chromaticIndexEdgeRemoval_top_eq` covers all $k \ge 1$.
- In Section 3.3 (line 666), the prose defines minimum $k$-chromatic index $j$-mixed edge removal
  sets using $\chi_j^k(G)$ instead of $\lambda_j^k(G)$;
  `IsMinChromaticIndexMixedRemovalSet` uses `chromaticIndexMixedRemoval`.

## Source & Attribution

- **Title**: Graph Coloring as a Measure of Network Vulnerability
- **Authors**: Grace Mulry, Mia DeStefano, Mason Nakamura, Rodrigo Rios, Nathan Shank
  (listed in `SOURCE_LICENSE.txt` as Mia Destefano, Grace Mulry,
  Mason Nakamura, Rodrigo Rios, Nathan Shank)
- **Copyright**: Copyright © 2022 the authors (retained under CC BY 4.0)
- **Source**: <https://arxiv.org/abs/2212.01284> (`arXiv:2212.01284v1`, submitted 2022-12-02)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  <https://creativecommons.org/licenses/by/4.0/> (legal text:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided without warranties of any kind; see Section 5 of the
  CC BY 4.0 legalcode (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv-2212.01284.lean`,
  `Papers/arxiv-2212.01284/*.lean`, `Papers/arxiv-2212.01284/README.md`, and
  `## Formalization Notes`) is an AI-generated adaptation translating the
  mathematical definitions, theorems, and proofs of the source preprint into Lean 4. No endorsement
  by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, theorems, and remarks in the compiled paper
`GraphColorV1.tex` (`arXiv:2212.01284v1`):

- **Core vulnerability parameters and general API**: edge, vertex, and mixed removal parameters for
  both vertex chromatic number (`G.chromaticNumber`) and edge chromatic index
  (`G.lineGraph.chromaticNumber`), failure-state characterizations, spanning-subgraph and
  color-class bounds, isomorphism invariance, and single-vertex-deletion reductions for
  vertex-homogeneous graphs.
- **Paths (`SimpleGraph.pathGraph n`)**: exact closed-form formulas for all six parameters.
- **Cycles (`SimpleGraph.cycleGraph n`, `3 ≤ n`)**: exact closed-form formulas for all six
  parameters via edge counts, `C_n - {v} ≃g P_{n-1}`, and `L(C_n) ≃g C_n`.
- **Complete graphs (`⊤ : SimpleGraph (Fin n)`)**: exact closed-form formulas for all six
  parameters, built on Mathlib's Turán theorem (`turanGraph`, `turanNumber`), round-robin
  1-factorizations (`roundRobinFactor`, `exists_isKFactorization_top_of_even_card`), and Vizing's
  theorem (`chromaticNumber_lineGraph_le_maxDegree_add_one`).
- **Section 4 strict-inequality witness**: an explicit 10-vertex 3-chromatic graph whose every
  proper 3-coloring uses each color at least 3 times while `chromaticVertexRemoval G 2 = 2`,
  demonstrating strict inequality in the color-class deletion upper bound (constructed to satisfy
  all structural properties in the Section 4 prose (Section 4, line 731), since the
  referenced image file `VertexRemoval.png` is absent from the source archive).

All theorems are proved unconditionally in Lean under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`); no external megatheorems or unproven conjectures are assumed.
The Python scripts referenced in Section 4 for $G(n, m)$ experiments are outside the formal
theorems of the paper.

## Module Structure

| Paper section | Lean module | Key declarations |
|:--- |:--- |:--- |
| §§2.1–2.2 (Chromatic number edge & vertex removal) | [`ChromaticNumber.lean`](Papers/arxiv_2212_01284/ChromaticNumber.lean) | `chromaticEdgeRemoval`, `chromaticVertexRemoval`, `chromaticEdgeRemoval_one` |
| §2.3 (Chromatic number mixed removal) | [`ChromaticNumberMixed.lean`](Papers/arxiv_2212_01284/ChromaticNumberMixed.lean) | `chromaticMixedRemoval`, `chromaticMixedRemoval_zero`, `chromaticMixedRemoval_eq_zero_of_chromaticVertexRemoval_le` |
| §§3.1–3.2 (Chromatic index edge & vertex removal) | [`ChromaticIndex.lean`](Papers/arxiv_2212_01284/ChromaticIndex.lean) | `chromaticIndexEdgeRemoval`, `chromaticIndexVertexRemoval`, `chromaticIndexEdgeRemoval_le_ncard_compl_colorSet` |
| §3.3 (Chromatic index mixed removal) | [`ChromaticIndexMixed.lean`](Papers/arxiv_2212_01284/ChromaticIndexMixed.lean) | `chromaticIndexMixedRemoval`, `chromaticIndexMixedRemoval_zero`, `chromaticIndexMixedRemoval_eq_zero_of_chromaticIndexVertexRemoval_le` |
| §§2.1–2.3 (Paths $P_n$) | [`PathsChromaticNumber.lean`](Papers/arxiv_2212_01284/PathsChromaticNumber.lean) | `chromaticEdgeRemoval_pathGraph`, `chromaticVertexRemoval_pathGraph`, `chromaticMixedRemoval_pathGraph` |
| §§3.1–3.3 (Paths $P_n$) | [`PathsChromaticIndex.lean`](Papers/arxiv_2212_01284/PathsChromaticIndex.lean) | `chromaticIndexEdgeRemoval_pathGraph`, `chromaticIndexVertexRemoval_pathGraph`, `chromaticIndexMixedRemoval_pathGraph` |
| §§2.1–2.3, §§3.1–3.3 (Cycles $C_n$) | [`Cycles.lean`](Papers/arxiv_2212_01284/Cycles.lean) | `chromaticEdgeRemoval_cycleGraph`, `chromaticVertexRemoval_cycleGraph`, `chromaticMixedRemoval_cycleGraph`, `chromaticIndexEdgeRemoval_cycleGraph`, `chromaticIndexVertexRemoval_cycleGraph`, `chromaticIndexMixedRemoval_cycleGraph` |
| §§2.1–2.3 (Complete graphs $K_n$) | [`CompleteChromaticNumber.lean`](Papers/arxiv_2212_01284/CompleteChromaticNumber.lean) | `chromaticEdgeRemoval_top`, `chromaticVertexRemoval_top`, `chromaticMixedRemoval_top` |
| §§3.1–3.3 (Complete graphs $K_n$) | [`CompleteChromaticIndex.lean`](Papers/arxiv_2212_01284/CompleteChromaticIndex.lean) | `chromaticIndexEdgeRemoval_top`, `chromaticIndexVertexRemoval_top`, `chromaticIndexMixedRemoval_top` |
| §4 (Conclusion witness) | [`Conclusion.lean`](Papers/arxiv_2212_01284/Conclusion.lean) | `conclusionWitnessGraph`, `three_le_card_colorFiber_conclusionWitnessGraph`, `chromaticVertexRemoval_conclusionWitnessGraph_two`, `chromaticVertexRemoval_lt_compl_colorSet_conclusionWitnessGraph` |
| Umbrella export | [`Papers/arxiv-2212.01284.lean`](Papers/arxiv_2212_01284/) | Re-exports all ten modules above |
