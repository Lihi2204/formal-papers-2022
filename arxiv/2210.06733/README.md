# Codes from incidence matrices of hypergraphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sudipta Mallik and Bahattin Yildiz, *Codes from incidence matrices of hypergraphs* (`arXiv:2210.06733v1`).

## Formalization Notes

This file records verified mathematical discrepancies found in the compiled LaTeX source `main.tex` of Sudipta Mallik and Bahattin Yildiz, *Codes from incidence matrices of hypergraphs* (`arXiv:2210.06733v1`).

### 1. Example 2.2 table rows 4–5 (`main.tex:118-121`)

- **Compiled statement (`main.tex:105-123`)**: For the complete 3-partite 3-uniform hypergraph with vertex set $V = \{x, y_1, y_2, z_1, z_2\}$ and edge set $E = \{\{x, y_1, z_1\}, \{x, y_1, z_2\}, \{x, y_2, z_1\}, \{x, y_2, z_2\}\}$, rows 4 and 5 of the table list $\operatorname{eonv}(\{x, y_i\}) = \varnothing$ and $\operatorname{eonv}(\{x, z_i\}) = \varnothing$.
- **Note**: Each subset $\{x, y_i\}$ intersects the two edges containing $y_{3-i}$ in the single vertex $x$ (cardinality $1$, which is odd), so $\operatorname{eonv}(\{x, y_1\}) = \{\{x, y_2, z_1\}, \{x, y_2, z_2\}\} \neq \varnothing$ and $\operatorname{eonv}(\{x, y_2\}) = \{\{x, y_1, z_1\}, \{x, y_1, z_2\}\} \neq \varnothing$. Similarly, $\operatorname{eonv}(\{x, z_1\}) = \{\{x, y_1, z_2\}, \{x, y_2, z_2\}\} \neq \varnothing$ and $\operatorname{eonv}(\{x, z_2\}) = \{\{x, y_1, z_1\}, \{x, y_2, z_1\}\} \neq \varnothing$.
- **Formalization**: The subsets containing $x$ together with an entire second partite set satisfy $\operatorname{eonv}(\{x, y_1, y_2\}) = \varnothing$ and $\operatorname{eonv}(\{x, z_1, z_2\}) = \varnothing$ (matching the zero-set characterization in the proof of Theorem 2.8).
- **Formalization**: Both the counterexample to the printed rows (`Papers.arxiv_2210_06733.example2_2_printed_pair_eonv_ne_empty`) and the corrected table entries (`Papers.arxiv_2210_06733.example2_2_eonv_table`) are proved under standard Lean axioms in `Papers/arxiv-2210.06733/Defs.lean`. No downstream theorem depends on this table typo.

## Source & Attribution

- **Title**: *Codes from incidence matrices of hypergraphs*
- **Author(s)**: Sudipta Mallik, Bahattin Yildiz
- **Copyright**: Copyright © 2022 Sudipta Mallik, Bahattin Yildiz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.06733 (`arXiv:2210.06733v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, example, remark, lemma, theorem, and corollary in `main.tex` (`arXiv:2210.06733v1`) is formalized in `namespace Papers.arxiv_2210_06733` and proved purely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or megatheorems. All binary linear codes, minimum distances, dual codes, self-orthogonality/self-duality predicates, cyclic codes, circulant matrices, projective spaces, and graphs are expressed on shared `Mathlib`, `TauCeti`, and `PaperLib` carriers. Open research question Question 3.3 (Section 3, line 485) poses an open problem rather than a claim and is recorded for completeness. A minor typographical slip in rows 4–5 of the table in Example 2.2 is documented and formally verified in `## Formalization Notes`.

## Module Map

- `Papers/arxiv-2210.06733.lean`: umbrella module importing all six component modules.
- `Papers/arxiv-2210.06733/Defs.lean`: Section 1 and Section 2 foundations (`IndexedHypergraph`, bridges to `Hypergraph`, `TauCeti.UniformHypergraph`, and `SimpleGraph`, `incMatrix`, `hypergraphCode`, `eonv`), Example 2.2 (`example2_2_eonv_table`, `example2_2_printed_pair_eonv_ne_empty`), Theorem 2.3 (`hammingMinDist_hypergraphCode_eq_sInf_card_eonv`, `hammingMinDist_hypergraphCode_eq_inf'_card_eonv`), and Corollary 2.4 (`rowSum_eq_iff_vecSupport_eq_eonv`).
- `Papers/arxiv-2210.06733/CompleteTripartite.lean`: Subsection 2.1 (`completeTripartiteHypergraph`, `tripartiteEonvCount`, three-case analysis, Theorem 2.8 `hammingMinDist_completeTripartiteHypergraph`, dimension `3n - 2`, and Examples 2.5–2.7 verifying `[8, 4, 4]`, `[27, 7, 9]`, and `[64, 10, 16]`).
- `Papers/arxiv-2210.06733/ProjectiveGeometry.lean`: Subsection 2.2 foundations (`PGPoint`, `pgPointEquivProjectivization`, `PGLine`, `pgHypergraph`, `IsPGHyperoval`, `affineHyperoval`, additive-subgroup cocycle lower bound `card_eonv_inter_pgLinesIn_ge`, Theorem 2.9(1) `pg_eonv_eq_empty_iff`, and Theorem 2.9(2) lower bound `pg_card_eonv_ge_of_pos`).
- `Papers/arxiv-2210.06733/ProjectiveGeometryBounds.lean`: Subsection 2.2 completion (hyperoval characterization `isPGHyperoval_iff_exists_affineHyperoval`, Theorem 2.9(2) equality `pg_card_eonv_eq_two_pow_sub_one_iff`, Theorem 2.9(3) bounds and equality `pg_card_eonv_ge_two_pow_sub_four`, `pg_card_eonv_ge_two_pow_sub_four_of_gt`, `pg_card_eonv_eq_two_pow_sub_four_iff`, `pg_card_eonv_eq_two_pow_sub_four_iff_index`, Corollary 2.10 `pg_le_hammingMinDist_hypergraphCode` and sharp `pg_hammingMinDist_hypergraphCode_eq`, and Example 2.11 / Figure 1 Fano plane `fanoHypergraph`, `fanoHypergraph_incMatrix_eq`, `fanoHypergraph_parameters`, and permutation equivalence to the binary `[7, 4, 3]` Hamming code `fanoHypergraph_isPermutationEquivalent_binaryHammingCode`).
- `Papers/arxiv-2210.06733/CirculantCyclic.lean`: Subsection 2.3 (`circulantHypergraph`, vertex/edge regularity, polynomial description of `eonv(S)` and `d(C)`, cyclic code identification `circulantHypergraph_hypergraphCode_eq_cyclicCodeOfGenPoly`, Theorem 2.12 `finrank_cyclicCodeOfGenPoly_gcd` and `finrank_circulantHypergraph_hypergraphCode`, Lemma 2.13 `odd_card_inter_iff_odd_card_inter_compl_of_even` and `odd_card_inter_iff_even_card_inter_compl_of_odd`, `blockCirculantHypergraph`, `12 × 12` examples for `m = 2, 3`, and Theorem 2.14 `hammingMinDist_blockCirculantHypergraph` with sharp `m = 1` value `hammingMinDist_blockCirculant_m_eq_one`).
- `Papers/arxiv-2210.06733/SelfDuality.lean`: Section 3 (`euclideanDual_hypergraphCode_eq_checkedBy`, `primalGraph` / `IsConnected`, Section 2 edge-cut observation `mem_eonv_iff_edge_cut_of_isUniform_two`, Remark 3.1 `finrank_hypergraphCode_of_isConnected_edge_card_le_two`, `not_isSelfDual_of_odd_or_lt_two_mul_card_sub_two`, `isSelfOrthogonal_hypergraphCode_iff_mul_transpose_eq_zero`, and `isSelfOrthogonal_hypergraphCode_iff_even_degree_and_even_inter`, connected 2-uniform rank `finrank_hypergraphCode_of_isConnected_isUniform_two`, Theorem 3.2 `isSelfDual_hypergraphCode_iff_of_isConnected_isUniform_two`, `SimpleGraph` specialization `isSelfDual_ofSimpleGraph_iff` and `not_isSelfDual_ofSimpleGraph_of_two_le_card`, and nontrivial self-dual witness `doubledPath3Hypergraph_isSelfDual`).

## Building

```bash
lake build
```
