# Subdigraphs of Prescribed Size and Out-Degree (`arXiv:2210.12699v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms of Raphael Steiner's paper *Subdigraphs of
prescribed size and out-degree*, resolving in the negative a 2006 digraph-splitting problem of Noga
Alon.

## Source & Attribution

- **Title**: *Subdigraphs of prescribed size and out‐degree*
- **Author(s)**: Raphael Steiner
- **Copyright**: Copyright © 2023 Raphael Steiner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.12699 (`arXiv:2210.12699v1`); DOI: https://doi.org/10.1002/jgt.23016; *Journal of Graph Theory*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, intermediate step, and theorem in `arXiv:2210.12699v1` is formalized
unconditionally on canonical directed graph (`Digraph`), tournament (`Digraph.IsTournament`),
loopless digraph (`Digraph.IsLoopless`), and arbitrary subdigraph (`Digraph.Subgraph`) carriers,
with all paper-specific declarations residing in `namespace Papers.arxiv_2210_12699`.

## Paper-to-Module Mapping

| Source section | Mathematical content | Lean module & primary declarations |
|:--- |:--- |:--- |
| Section 1, Problem 1 & negative answer | Alon's 2006 constant-deficit subdigraph problem and its refutation via tournaments | `Papers/arxiv_2210_12699/MainResult.lean`: `AlonSubdigraphProblem`, `exists_tournament_subdigraph_minOutDegree_lt_sub`, `not_alonSubdigraphProblem` |
| Section 1, Theorem 1 | Infinite sequence of $2n$-vertex tournaments of minimum out-degree $s = n - 1$ whose $n$-vertex subdigraphs all have minimum out-degree $\le \frac{s}{2} - (\frac{1}{2} + o(1)) \log_3(s)$ | `Papers/arxiv_2210_12699/MainResult.lean`: `steinerLittleO`, `isLittleO_steinerLittleO`, `exists_infinite_seq_tournament_subdigraph_minOutDegree_le`, `frequently_exists_tournament_subdigraph_minOutDegree_le` |
| Section 1, Extremal function $d(s)$ | Largest guaranteed $n$-vertex subdigraph minimum out-degree $d(s)$ and logarithmic lower bound on $\frac{s}{2} - d(s)$ | `Papers/arxiv_2210_12699/MainResult.lean`: `maxGuaranteedSubdigraphOutDegree`, `le_maxGuaranteedSubdigraphOutDegree_iff`, `steinerLittleO_mul_logb_le_sub_maxGuaranteedSubdigraphOutDegree`, `frequently_logb_le_sub_maxGuaranteedSubdigraphOutDegree` |
| Section 2, Vertex-deletion deduction | Single-vertex deletion $D_k$ from $T_k$ with $\delta^+(D_k) = n - 1$ and arbitrary $n$-vertex subdigraph bound $\delta^+(D') \le \delta^+(D_k[X]) = \delta^+(T_k[X])$ | `Papers/arxiv_2210_12699/MainResult.lean`: `subgraph_minOutDegree_le_induceSubgraph`, `steinerDeletedTournament`, `isTournament_steinerDeletedTournament`, `minOutDegree_steinerDeletedTournament`, `subdigraph_minOutDegree_steinerDeletedTournament_le_real` |
| Section 2, Recursive construction & Theorem 2 | Iterated cyclic-join tournaments $(T_k)_{k \ge 0}$ on $3^k$ vertices, exact $\frac{3^k - 1}{2}$-regularity, inductive bound $\delta^+(T_k[X]) \le \frac{\frac{3^k - 1}{2} - k}{2}$ for $\lvert X \rvert \le \frac{3^k - 1}{2}$, and exact tightness | `Papers/arxiv_2210_12699/IteratedTournament.lean`: `steinerTournament`, `steinerPart`, `steinerPartIso`, `steinerShiftIso`, `isTournament_steinerTournament`, `outDegree_steinerTournament_real`, `induce_minOutDegree_steinerTournament_le_real`, `exists_tournament_pow_three_induce_minOutDegree_le`, `steinerTightSet`, `induce_minOutDegree_steinerTightSet_real` |
