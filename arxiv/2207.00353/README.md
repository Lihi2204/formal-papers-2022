# Vertex-Degree-Function Indices of Connected $(n,m)$-Graphs of Maximum Degree at Most Four

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the paper *On the Vertex-Degree-Function Indices of Connected $(n,m)$-Graphs of Maximum Degree at Most Four* (`arXiv:2207.00353v2`).

## Formalization Notes

Source: Abeer M. Albalahi, Igor Ž. Milovanović, Zahid Raza, Akbar Ali, Amjad E. Hamza, *On the Vertex-Degree-Function Indices of Connected $(n,m)$-Graphs of Maximum Degree at Most Four*, `arXiv:2207.00353v2` ([https://arxiv.org/abs/2207.00353](https://arxiv.org/abs/2207.00353), compiled source in `main.tex`).

### 1. Omitted Degree-1-Free Boundary Cases in Equality Characterizations

- **Compiled source locations (`arXiv:2207.00353v2`)**:
  - `main.tex`, Theorem 2 (lines 220–223 and 236–239),
  - Corollary 1 (line 302),
  - Corollary 2 (line 348),
  - Corollary 3 (line 383),
  - Corollary 4 (line 423),
  - Theorem 3 (lines 444–447 and 459–462).
- **Note**: Each of these results states that equality holds if and only if the degree set $D(G)$ of the connected chemical $(n, m)$-graph $G$ (with $n \ge 5$, and $n \ge 11$ for $\overline{F}$) is:
  - $\{1, 2, 4\}$ with $n_2 = 1$ when $2m - n \equiv 1 \pmod 3$,
  - $\{1, 3, 4\}$ with $n_3 = 1$ when $2m - n \equiv 2 \pmod 3$, and
  - $\{1, 4\}$ when $2m - n \equiv 0 \pmod 3$.
- **Mathematical explanation**: Equality holds if and only if $n_2 + n_3 \le 1$, which fixes $(n_2, n_3) \in \{(0,0), (1,0), (0,1)\}$ according to $(2m - n) \bmod 3$. Since $n \ge 5$ and $G$ is connected with $m \ge n - 1$, $n_4 \ge 1$ always holds. When $2m - n \equiv 2 \pmod 3$ (`(n_2, n_3) = (0, 1)`), the handshaking identity $n_1 + 3 + 4n_4 = 2m$ forces $n_1$ to be odd, hence $n_1 \ge 1$ and $D(G) = \{1, 3, 4\}$ is exact. However, $n_1 = 0$ is realized in the remaining two residue classes:
  - When $2m - n \equiv 0 \pmod 3$ and $2m = 4n$, any connected $4$-regular graph on $n \ge 5$ vertices achieves equality (`n_2 = n_3 = 0`) with $D(G) = \{4\} \neq \{1, 4\}$.
  - When $2m - n \equiv 1 \pmod 3$ and $2m = 4n - 2$, any connected graph obtained by subdividing one edge of a connected $4$-regular graph on $n - 1 \ge 5$ vertices achieves equality (`n_2 = 1`, `n_3 = 0`) with $D(G) = \{2, 4\} \neq \{1, 2, 4\}$.
- **Verified Lean counterexamples and literal-statement refutations (`Papers/arxiv_2207_00353/ErrataWitnesses.lean`, graphs in `ChemicalGraphs.lean`)**:
  All four counterexamples satisfy every standing and local hypothesis of the paper (finite, simple, connected, maximum degree at most $4$, $n \ge 5$ or $n \ge 11$), and all declarations live in `Papers.arxiv_2207_00353`:
  1. $K_5$ (`⊤ : SimpleGraph (Fin 5)`, $n = 5$, $m = 10$, $2m - n = 15 \equiv 0 \pmod 3$, $D(K_5) = \{4\} \neq \{1, 4\}$): achieves equality across Theorem 2, Theorem 3, Corollaries 1–3, and Corollary 4 ($\Pi_{1,a}$, $\Pi_{2,a}$) in `Papers.arxiv_2207_00353.top_fin_five_errata_general` and `top_fin_five_errata_concrete`, providing a counterexample to the literal $\{1, 4\}$ equivalence in `thm1_literal_equality_false_mod_zero`.
  2. `subdividedK5` (`Fin 6`, $n = 6$, $m = 11$, $2m - n = 16 \equiv 1 \pmod 3$, $D(G) = \{2, 4\} \neq \{1, 2, 4\}$, $n_2 = 1$): achieves equality across Theorem 2, Theorem 3, Corollaries 1–3, and Corollary 4 ($\Pi_{1,a}$, $\Pi_{2,a}$) in `Papers.arxiv_2207_00353.subdividedK5_errata_general` and `subdividedK5_errata_concrete`, providing a counterexample to the literal $\{1, 2, 4\}$ equivalence in `thm1_literal_equality_false_mod_one`.
  3. `circulantFour11` ($C_{11}(1, 2)$ on `Fin 11`, $n = 11 \ge 11$, $m = 22$, $2m - n = 33 \equiv 0 \pmod 3$, $D(G) = \{4\} \neq \{1, 4\}$): achieves $\overline{F}(G) = \text{forgottenChemicalBound } 11\ 22 = 1056$ in `Papers.arxiv_2207_00353.circulantFour11_errata_forgottenCoindex`, providing a counterexample to the literal $\{1, 4\}$ equivalence for $\overline{F}$ in `forgottenCoindex_literal_equality_false_mod_zero`.
  4. `subdividedCirculant12` (`Fin 12`, $n = 12 \ge 11$, $m = 23$, $2m - n = 34 \equiv 1 \pmod 3$, $D(G) = \{2, 4\} \neq \{1, 2, 4\}$, $n_2 = 1$): achieves $\overline{F}(G) = \text{forgottenChemicalBound } 12\ 23 = 1268$ in `Papers.arxiv_2207_00353.subdividedCirculant12_errata_forgottenCoindex`, providing a counterexample to the literal $\{1, 2, 4\}$ equivalence for $\overline{F}$ in `forgottenCoindex_literal_equality_false_mod_one`.
- **Amended characterization (`Papers/arxiv_2207_00353/MainBounds.lean`)**:
  `Papers.arxiv_2207_00353.IsExtremalChemicalDegreeSet` includes both degree-1-free boundary degree sets (`{1, 4} ∨ {4}` for $2m - n \equiv 0 \pmod 3$, and `{1, 2, 4} ∨ {2, 4}` with $n_2 = 1$ for $2m - n \equiv 1 \pmod 3$). The helper `isExtremalChemicalDegreeSet_of_one_mem_degreeSet` recovers the paper's exact `{1, 4}` and `{1, 2, 4}` forms whenever `1 ∈ G.degreeSet`.

### 2. Prose Assignment Swap Preceding Corollary 4

- **Compiled source location (`arXiv:2207.00353v2`)**: `main.tex`, Section 2, line 388.
- **Note**: Line 388 writes *"if we take $f(x)=(n-1-x)x^2$, or $f(x)=\ln x^{ax}$, or $f(x)=\ln x^a$, then $H_f$ is the forgotten topological coindex $\overline{F}(G)$ ..., or the natural logarithm of the general multiplicative first Zagreb index $\ln \Pi_{1,a}$, or the natural logarithm of the general multiplicative second Zagreb index $\ln \Pi_{2,a}$, respectively"*. This reverses the correspondence for $\ln \Pi_{1,a}$ and $\ln \Pi_{2,a}$ relative to Section 1 (`main.tex:132`), the condition bullets (`main.tex:390–391`), and the actual inequalities proved in Corollary 4 (`main.tex:397–413, 423`), where $f(x) = \ln x^a$ gives $\ln \Pi_{1,a}$ and $f(x) = \ln x^{ax}$ gives $\ln \Pi_{2,a}$.
- **Verified Lean witness (`Papers/arxiv_2207_00353/ErrataWitnesses.lean`)**:
  On the path graph $P_3$ (`pathGraph 3`), `Papers.arxiv_2207_00353.pathGraph_three_log_genMulFirstZagrebIndex`, `pathGraph_three_log_genMulSecondZagrebIndex`, and `pathGraph_three_zagreb_label_swap_ne` verify that $\ln \Pi_{1,1}(P_3) = H_{d \mapsto \ln d}(P_3) = \ln 2$ whereas $H_{d \mapsto \ln d^d}(P_3) = \ln \Pi_{2,1}(P_3) = \ln 4 \neq \ln 2$.

## Source & Attribution

- **Title**: *On the Vertex-Degree-Function Indices of Connected $(n,m)$-Graphs of Maximum Degree at Most Four*
- **Authors**: Abeer M. Albalahi, Igor Ž. Milovanović, Zahid Raza, Akbar Ali, Amjad E. Hamza
- **Source**: [https://arxiv.org/abs/2207.00353](https://arxiv.org/abs/2207.00353) (`arXiv:2207.00353v2`, submitted 2022-07-01, revised 2023-04-08; no DOI listed in source metadata)
- **Copyright**: Copyright © 2022 the authors, retained under the license below.
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: The source work and this adaptation are provided as-is without warranties of any kind (see Section 5 of the CC BY 4.0 legal code at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2207_00353/*.lean`, `Papers/arxiv_2207_00353.lean`) and its accompanying documentation (`README.md`) are an AI-generated adaptation translated and verified from the source preprint. Where the source equality conditions omit connected chemical graphs with no vertices of degree `1`, the Lean formalization uses the sharp corrected characterization and documents explicit counterexamples in [Formalization Notes](#formalization-notes). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, identities, lemmas, theorems, and corollaries in Sections 1 and 2 of main.tex, with zero `sorry`s and zero omitted cases, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All paper-specific declarations live strictly inside `namespace Papers.arxiv_2207_00353`, built upon the reusable topological-index foundations in [`PaperLib/Combinatorics/TopologicalIndex/VertexFunction.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/TopologicalIndex/VertexFunction.lean).

## Section-to-Module Mapping

| Source Reference (`main.tex`) | Module | Principal Lean Declarations |
|:--- |:--- |:--- |
| Section 1, Eqs. `(1)`–`(2)` & index specializations | [`PaperLib/Combinatorics/TopologicalIndex/VertexFunction.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/TopologicalIndex/VertexFunction.lean) | `SimpleGraph.degreeCount`, `SimpleGraph.vertexDegreeFunctionIndex`, `SimpleGraph.vertexDegreeSumIndex`, `SimpleGraph.vertexDegreeCoindex`, `SimpleGraph.vertexDegreeSumIndex_add_vertexDegreeCoindex`, `SimpleGraph.genZerothOrderRandicIndex`, `SimpleGraph.genZerothOrderRandicCoindex`, `SimpleGraph.forgottenCoindex`, `SimpleGraph.variableSumLodegIndex`, `SimpleGraph.variableSumExdegIndex`, `SimpleGraph.genMulFirstZagrebIndex`, `SimpleGraph.genMulSecondZagrebIndex` |
| Section 2, Eqs. `(3)`–`(9)` (`(1, 4)`-elimination) | [`MainBounds.lean`](Papers/arxiv_2207_00353/MainBounds.lean) | `Papers.arxiv_2207_00353.xiOne`, `xiTwo`, `gammaIndex`, `chemical_degreeCount_relations`, `chemical_vertexDegreeFunctionIndex_eq_sum`, `chemical_vertexDegreeFunctionIndex_eq`, `degreeCount_two_add_two_mul_three_mod_three` |
| Section 2, Lemma 1 | [`MainBounds.lean`](Papers/arxiv_2207_00353/MainBounds.lean) | `Papers.arxiv_2207_00353.gammaIndex_lt_min_of_two_le`, `max_lt_gammaIndex_of_two_le` |
| Section 2, Theorem 2 | [`MainBounds.lean`](Papers/arxiv_2207_00353/MainBounds.lean) | `Papers.arxiv_2207_00353.chemicalBound`, `IsExtremalChemicalDegreeSet`, `isExtremalChemicalDegreeSet_iff_degreeCount`, `vertexDegreeFunctionIndex_le_chemicalBound`, `chemicalBound_le_vertexDegreeFunctionIndex` |
| Section 2, Corollary 1 (${}^0\!R_\alpha$) & Eq. `(10)` | [`RandicExdegLodeg.lean`](Papers/arxiv_2207_00353/RandicExdegLodeg.lean) | `Papers.arxiv_2207_00353.xi_ineq_randic_neg`, `xi_ineq_randic_pos`, `randicChemicalBound`, `genZerothOrderRandicIndex_le_randicChemicalBound`, `randicChemicalBound_le_genZerothOrderRandicIndex` |
| Section 2, Corollary 2 ($SEI_a$) & Eq. `(11)` | [`RandicExdegLodeg.lean`](Papers/arxiv_2207_00353/RandicExdegLodeg.lean) | `Papers.arxiv_2207_00353.xi_ineq_exdeg_neg`, `xi_ineq_exdeg_pos`, `exdegChemicalBound`, `variableSumExdegIndex_le_exdegChemicalBound`, `exdegChemicalBound_le_variableSumExdegIndex` |
| Section 2, Corollary 3 ($SLI_a$) | [`RandicExdegLodeg.lean`](Papers/arxiv_2207_00353/RandicExdegLodeg.lean) | `Papers.arxiv_2207_00353.lodegThreshold`, `lodegThreshold_pos`, `lodegThreshold_lt_one`, `xi_ineq_lodeg`, `lodegChemicalBound`, `variableSumLodegIndex_le_lodegChemicalBound` |
| Section 2, Corollary 4 ($\Pi_{1,a}$, $\Pi_{2,a}$, $\overline{F}$) | [`ZagrebForgotten.lean`](Papers/arxiv_2207_00353/ZagrebForgotten.lean) | `Papers.arxiv_2207_00353.mulFirstZagrebChemicalBound`, `genMulFirstZagrebIndex_le_mulFirstZagrebChemicalBound`, `mulFirstZagrebChemicalBound_le_genMulFirstZagrebIndex`, `mulSecondZagrebChemicalBound`, `mulSecondZagrebChemicalBound_le_genMulSecondZagrebIndex`, `genMulSecondZagrebIndex_le_mulSecondZagrebChemicalBound`, `forgottenChemicalBound`, `forgottenCoindex_le_forgottenChemicalBound` |
| Section 2, Theorem 3 | [`MainBounds.lean`](Papers/arxiv_2207_00353/MainBounds.lean) | `Papers.arxiv_2207_00353.vertexDegreeSumIndex_add_coindex_le`, `le_vertexDegreeSumIndex_add_coindex` |
| Concrete chemical graphs & invariants | [`ChemicalGraphs.lean`](Papers/arxiv_2207_00353/ChemicalGraphs.lean) | `Papers.arxiv_2207_00353.starChemicalGraph`, `subdividedStar6`, `subdividedStar7`, `doubleLeafTree11`, `subdividedK5`, `circulantFour11`, `subdividedCirculant12`, `top_fin_five_invariants` |
| Counterexamples & literal-statement refutations | [`ErrataWitnesses.lean`](Papers/arxiv_2207_00353/ErrataWitnesses.lean) | `Papers.arxiv_2207_00353.top_fin_five_errata_general`, `subdividedK5_errata_general`, `circulantFour11_errata_forgottenCoindex`, `subdividedCirculant12_errata_forgottenCoindex`, `thm1_literal_equality_false_mod_zero`, `thm1_literal_equality_false_mod_one`, `forgottenCoindex_literal_equality_false_mod_zero`, `forgottenCoindex_literal_equality_false_mod_one`, `pathGraph_three_zagreb_label_swap_ne` |
| Positive extremal & strict-inequality witnesses | [`Witnesses.lean`](Papers/arxiv_2207_00353/Witnesses.lean) | `Papers.arxiv_2207_00353.starChemicalGraph_positive_witness`, `subdividedStar6_positive_witness`, `subdividedStar7_positive_witness`, `doubleLeafTree11_positive_witness`, `pathGraph_five_strict_witness`, `pathGraph_eleven_forgotten_strict_witness` |
| Umbrella module | [`../arxiv_2207_00353.lean`](Papers/arxiv_2207_00353/) | Re-exports all six paper modules |

## Summary of Equality Characterization Notes

For connected graphs of maximum degree at most $4$ with $n \ge 5$ vertices and $m$ edges, achieving $n_2 + n_3 \le 1$ guarantees $n_4 \ge 1$, and handshaking parity forces $n_1 \ge 1$ when $2m - n \equiv 2 \pmod{3}$. However, connected graphs with no vertices of degree $1$ also realize equality when $2m = 4n$ (degree set $\{4\}$, e.g., $K_5$ or `circulantFour11`) or when $2m = 4n - 2$ (degree set $\{2, 4\}$, e.g., one-edge subdivisions `subdividedK5` or `subdividedCirculant12`). The predicate `Papers.arxiv_2207_00353.IsExtremalChemicalDegreeSet` captures the exact necessary and sufficient condition across all cases. Detailed references, machine-checked counterexamples, and universe-polymorphic refutations of the literal degree-1-only equality claims appear in [Formalization Notes](#formalization-notes).

## Build and Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2207_00353
```
