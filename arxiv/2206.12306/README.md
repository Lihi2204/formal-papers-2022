# Maximum Independent Set of Cliques and The Generalized Mantel's Theorem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hossein Teimoori Faal, *Maximum Independent Set of Cliques and The Generalized Mantel's Theorem* (`arXiv:2206.12306v1`, 2022-06-24), verified completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s.

All formalizable definitions, examples, lemmas, propositions, and theorems of the compiled source paper (`MaximumIndepCliqueMantelJune2022.tex`) are covered: edge and clique values, the four-vertex example $G_1$ (Figure 1), the clique handshaking lemma, Mantel's theorem via maximum independent sets, Edge Mantel's theorem (with a counterexample to an intermediate proof step and an unconditional proof via single-vertex deletion), the Clique Mantel theorem, and Kelly's lemma.

## Formalization Notes

Formalization notes for Hossein Teimoori Faal, *Maximum Independent Set of Cliques and The Generalized Mantel's Theorem* (`arXiv:2206.12306v1`, 2022-06-24; compiled source `MaximumIndepCliqueMantelJune2022.tex`).

### 1. Theorem 3.3 (Edge Mantel's Theorem) Intermediate Matching Bound

1. **Source location**: Section 3, proof of Theorem 3.3 (Edge Mantel's Theorem), `MaximumIndepCliqueMantelJune2022.tex`, lines 474–480:
   > Since $G$ is a $K_4$-free graph, $N_G(u) \cap N_G(v)$ is an independent set of edges for any edge $e = uv \in E(G)$. Therefore, by maximality of $A$, we have
   > $$\mathrm{val}_G(e) = |N_G(u) \cap N_G(v)| \leq |A| \qquad (3.6)$$
   where $A$ is a maximum matching of $G$.

2. **Note**:
   For an edge $e = uv \in E(G)$, the common neighborhood $N_G(u) \cap N_G(v)$ is a subset of vertices (not a set of edges). When $G$ is $K_4$-free, $N_G(u) \cap N_G(v)$ is an independent set of **vertices** (`Papers.arxiv_2206_12306.isIndepSet_commonNeighbors_of_cliqueFree_four`), so its cardinality is bounded above by the vertex independence number $\alpha(G)$ (`Papers.arxiv_2206_12306.edgeValue_le_indepNum_of_cliqueFree_four`), rather than by the matching number $\nu(G) = |A|$.

3. **Compiling Lean counterexample (`Papers/arxiv_2206_12306/Mantel.lean`)**:
   The $3$-page book graph $B_3 = K_2 \vee I_3$ (`SimpleGraph.bookGraph 3` on `Fin 2 ⊕ Fin 3`) satisfies every standing and local assumption of the paper and Theorem 3.3: it is finite, simple, undirected, and $K_4$-free (`Papers.arxiv_2206_12306.bookGraph_three_cliqueFree_four`).
   - Its spine edge $e = s(\mathrm{inl}\ 0, \mathrm{inl}\ 1)$ lies in $E(B_3)$ (`Papers.arxiv_2206_12306.bookGraph_three_spine_mem_edgeFinset`) and has edge value $\mathrm{val}_{B_3}(e) = 3$ (`Papers.arxiv_2206_12306.bookGraph_three_edgeValue_spine`).
   - Every matching $A$ of $B_3$ covers at least one spine endpoint per edge, so $|A| \le 2$ (`Papers.arxiv_2206_12306.card_le_two_of_isMatchingSet_bookGraph_three`, `Papers.arxiv_2206_12306.bookGraph_three_maxMatchingSize_eq_two`).
   - Consequently, $\mathrm{val}_{B_3}(e) = 3 > 2 \ge |A|$ for every matching $A$ of $B_3$, giving a counterexample to inequality (3.6) (`Papers.arxiv_2206_12306.not_bookGraph_three_edgeValue_le_matching_card`).

4. **Amended bounds and unconditional proof of Theorem 3.3 (`Papers/arxiv_2206_12306/Mantel.lean`)**:
   - The valid matching-sum and complement-sum inequalities from the proof of Theorem 3.3 ($\sum_{e \in A} \mathrm{val}_G(e) \le t$ and $2t \le \sum_{e \in B} \mathrm{val}_G(e)$) are formalized in `Papers.arxiv_2206_12306.sum_edgeValue_mem_matching_le_triangles` and `Papers.arxiv_2206_12306.two_mul_triangles_le_sum_edgeValue_compl`.
   - The corrected edge-value bounds are `Papers.arxiv_2206_12306.edgeValue_le_indepNum_of_cliqueFree_four` ($\mathrm{val}_G(e) \le \alpha(G)$ for $K_4$-free $G$) and `Papers.arxiv_2206_12306.two_mul_edgeValue_add_one_le_card_edgeFinset` ($2\,\mathrm{val}_G(e) + 1 \le |E(G)|$ for any finite simple graph).
   - The conclusion $t \le m^2 / 8$ of Theorem 3.3 holds unconditionally for every finite simple graph (even without $K_4$-freeness) and is proved by induction on $|V(G)|$ via single-vertex deletion in `Papers.arxiv_2206_12306.eight_mul_card_cliqueFinset_three_le_sq`, `Papers.arxiv_2206_12306.card_cliqueFinset_three_le_sq_div_eight`, and `Papers.arxiv_2206_12306.edge_mantel`.

### 2. Routine Hypothesis Notes

- **Theorem 3.4 (Clique Mantel's Theorem, lines 567–591)**: The division by $\omega(G) - 1$ requires $\omega(G) \ge 2$ (consistent with $k > 1$ in the Introduction), made explicit in `Papers.arxiv_2206_12306.clique_mantel` (`2 ≤ ω`) and `Papers.arxiv_2206_12306.clique_mantel_cliqueNum` (`2 ≤ G.cliqueNum`).
- **Lemma 2.5 (Eq. (2.3), lines 255–264) & Proposition 4.1 (Kelly's Lemma, lines 647–656)**: Formalized without the unnecessary restrictions $k \ge 1$ (in `Papers.arxiv_2206_12306.sum_cliqueValue_eq_mul_card_cliqueFinset`) and no isolated vertices (in `Papers.arxiv_2206_12306.kelly_lemma`).

## Source & Attribution

- **Title**: *Maximum Independent Set of Cliques and The Generalized Mantel's Theorem*
- **Author**: Hossein Teimoori Faal
- **Source**: [https://arxiv.org/abs/2206.12306](https://arxiv.org/abs/2206.12306) (`arXiv:2206.12306v1`, 2022-06-24)
- **Copyright**: Copyright © 2022 Hossein Teimoori Faal (retained under CC BY 4.0)
- **License**: Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), [legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided without warranties under Section 5 of CC BY 4.0.
- **Modifications**: The Lean 4 modules (`Papers/arxiv_2206_12306.lean` and `Papers/arxiv_2206_12306/*.lean`) and documentation (`README.md`) are an AI-generated Lean 4 formalization adapted from the source preprint.
- **Non-Endorsement**: No endorsement by the original author is implied.

## Module Structure

- [`Papers/arxiv_2206_12306.lean`](Papers/arxiv_2206_12306/): Umbrella module re-exporting all submodules.
- [`Papers/arxiv_2206_12306/CliqueValue.lean`](Papers/arxiv_2206_12306/CliqueValue.lean): Section 2 definitions of edge values (`Papers.arxiv_2206_12306.edgeValue`) and clique values (`Papers.arxiv_2206_12306.cliqueValue`), the four-vertex example graph $G_1$ (`Papers.arxiv_2206_12306.exampleGraphG1`), and the clique handshaking lemma (`Papers.arxiv_2206_12306.sum_cliqueValue_eq_mul_card_cliqueFinset`).
- [`Papers/arxiv_2206_12306/Mantel.lean`](Papers/arxiv_2206_12306/Mantel.lean): Section 3 extremal bounds — Mantel's theorem (`Papers.arxiv_2206_12306.mantel_of_cliqueFree_three`), the Edge Mantel theorem (`Papers.arxiv_2206_12306.edge_mantel`), the `SimpleGraph.bookGraph 3` counterexample to the intermediate matching inequality (`Papers.arxiv_2206_12306.not_bookGraph_three_edgeValue_le_matching_card`), repaired edge-value bounds, and the Clique Mantel theorem (`Papers.arxiv_2206_12306.clique_mantel`, `Papers.arxiv_2206_12306.clique_mantel_cliqueNum`).
- [`Papers/arxiv_2206_12306/Kelly.lean`](Papers/arxiv_2206_12306/Kelly.lean): Section 4 Kelly's lemma (`Papers.arxiv_2206_12306.kelly_lemma`, `Papers.arxiv_2206_12306.kelly_lemma_int`, `Papers.arxiv_2206_12306.kelly_lemma_deleteVerts`) and its specialization to $k$-cliques (`Papers.arxiv_2206_12306.kelly_lemma_clique`).

## Source-to-Lean Correspondence

| Paper item | Source location | Lean declaration(s) |
|:--- |:--- |:--- |
| Definition 2.1 & Remark 2.2 | Sec. 2 (L184–201) | `Papers.arxiv_2206_12306.edgeValue`, `Papers.arxiv_2206_12306.edgeValue_mk`, `Papers.arxiv_2206_12306.Iso.edgeValue_eq` |
| Example 2.3 & Figure 1 | Sec. 2 (L203–231) | `Papers.arxiv_2206_12306.exampleGraphG1`, `Papers.arxiv_2206_12306.exampleGraphG1_edgeFinset_eq`, `Papers.arxiv_2206_12306.exampleGraphG1_edgeValues` |
| Definition 2.4 | Sec. 2 (L239–250) | `Papers.arxiv_2206_12306.cliqueValue`, `Papers.arxiv_2206_12306.cliqueValue_eq_card_biInter`, `Papers.arxiv_2206_12306.Iso.cliqueValue_eq` |
| Lemma 2.5 & Eq. (2.3) | Sec. 2 (L255–310) | `Papers.arxiv_2206_12306.sum_cliqueValue_eq_mul_card_cliqueFinset`, `Papers.arxiv_2206_12306.sum_cliqueValue_one_eq_twice_edges`, `Papers.arxiv_2206_12306.sum_edgeValue_eq_three_mul_card_cliqueFinset_three` |
| Theorem 3.1 (Mantel) | Sec. 3 (L340–410) | `Papers.arxiv_2206_12306.degree_le_card_of_isMaximumIndepSet`, `Papers.arxiv_2206_12306.card_edgeFinset_le_sum_degree_compl_of_isIndepSet`, `Papers.arxiv_2206_12306.four_mul_card_edgeFinset_le_sq`, `Papers.arxiv_2206_12306.mantel_of_cliqueFree_three` |
| Theorem 3.3 (Edge Mantel) | Sec. 3 (L438–559) | `Papers.arxiv_2206_12306.sum_edgeValue_mem_matching_le_triangles`, `Papers.arxiv_2206_12306.two_mul_triangles_le_sum_edgeValue_compl`, `Papers.arxiv_2206_12306.eight_mul_card_cliqueFinset_three_le_sq`, `Papers.arxiv_2206_12306.edge_mantel` |
| Theorem 3.4 (Clique Mantel) | Sec. 3 (L567–591) | `Papers.arxiv_2206_12306.mul_cliqueValue_le_card_cliqueFinset_sub_one`, `Papers.arxiv_2206_12306.mul_card_cliqueFinset_succ_le_sq`, `Papers.arxiv_2206_12306.clique_mantel`, `Papers.arxiv_2206_12306.clique_mantel_cliqueNum` |
| Proposition 4.1 (Kelly's Lemma) | Sec. 4 (L647–656) | `Papers.arxiv_2206_12306.kelly_lemma`, `Papers.arxiv_2206_12306.kelly_lemma_int`, `Papers.arxiv_2206_12306.kelly_lemma_deleteVerts`, `Papers.arxiv_2206_12306.kelly_lemma_clique` |

See `## Formalization Notes` for the formalization note on the proof of Theorem 3.3 (Edge Mantel's Theorem).

## Building

```bash
lake build
lake exe axioms --module Papers.arxiv_2206_12306
```
