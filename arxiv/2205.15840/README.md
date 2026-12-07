# On the $k$-independence number of graph products (`arXiv:2205.15840v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On the $k$-independence number of graph products*
- **Author(s)**: Aida Abiad, Hidde Koerts
- **Copyright**: Copyright © 2022 Aida Abiad and Hidde Koerts (retained under CC BY 4.0).
- **Source**: [https://arxiv.org/abs/2205.15840](https://arxiv.org/abs/2205.15840) (`arXiv:2205.15840v2`; arXiv math.CO, `2022-05-31`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2205_15840.lean`, `Papers/arxiv_2205_15840/*.lean`) and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Fidelity Notes

This formalization covers all mathematical statements (definitions, propositions, lemmas, theorems, corollaries, remarks, and concrete counterexamples/tightness witnesses) in Sections 1–6 of `On_the_k-independence_number_of_graph_products.tex` (`arXiv:2205.15840v2`).

- **Canonical carriers**: Graph powers (`SimpleGraph.graphPower`), $k$-independence numbers (`SimpleGraph.distIndepNum`), distance-$k$ chromatic numbers (`SimpleGraph.distChromaticNum`), and graph products (`boxProd`, `strongProd`, `tensorProd`, `lexProd`) reuse canonical `Mathlib` and `PaperLib` definitions; isolated vertex count (`Papers.arxiv_2205_15840.isolatedCount`) is defined locally in `LexicographicProduct.lean` because `PaperLib.Combinatorics.SimpleGraph.DegreeTwoSmoothing` (which defines `SimpleGraph.isolatedCount`) cannot be co-imported with `PaperLib.Combinatorics.FailedZeroForcing.Products` (`SimpleGraph.lexProd`) due to an upstream `SimpleGraph.wheelGraph` collision.
- **Routine finiteness / nonemptiness hypotheses**: Graph-size invariants (`SimpleGraph.indepNum`, `SimpleGraph.distIndepNum`, `Papers.arxiv_2205_15840.isolatedCount`, and `SimpleGraph.distChromaticNum` cardinality bounds) carry standard finiteness hypotheses (`[Finite V]` / `[Fintype V]`). Theorem 5.4 (`Papers.arxiv_2205_15840.distIndepNum_lexProd`) explicitly includes `[Nonempty V₂]`, matching the standard nonempty-graph assumption used in the paper's proof ($v \in V(G_2)$). Natural-number `.dist` specializations for non-connected products carry explicit `Reachable` hypotheses alongside unguarded extended-distance (`edist` in `ℕ∞`) characterizations.

## Formalization Notes

None.

## Section-to-Module Mapping

| Paper Section / Results | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Root umbrella | `Papers/arxiv_2205_15840.lean` | Re-exports all five section modules |
| Sections 1–2: Strong product (`prop:strongproductgraphdistance`, `lem:strongproductpowerequivalence`, `cor:strongproductrelation`, `thm:product_graphs_strong_lower_bound`, line 132) | `Papers/arxiv_2205_15840/StrongProduct.lean` | `Papers.arxiv_2205_15840.edist_strongProd`, `Papers.arxiv_2205_15840.dist_strongProd`, `Papers.arxiv_2205_15840.graphPower_strongProd`, `Papers.arxiv_2205_15840.indepNum_graphPower_strongProd`, `Papers.arxiv_2205_15840.strongProd_indepNum_ge_mul`, `Papers.arxiv_2205_15840.distIndepNum_mul_le_strongProd`, non-commutation witnesses for `□`, `tensorProd`, `lexProd` |
| Section 3: Cartesian product (`thm:Vizing`, `prop:cartesianproductgraphdistance`, `thm:product_graphs_cartesian_bounds`, Jha–Slutzki Cor. 2.5, Remark `(i)`–`(iii)`) | `Papers/arxiv_2205_15840/CartesianProduct.lean` | `Papers.arxiv_2205_15840.edist_boxProd`, `Papers.arxiv_2205_15840.dist_boxProd_of_reachable`, `Papers.arxiv_2205_15840.dist_boxProd`, `Papers.arxiv_2205_15840.vizing_indepNum_boxProd`, `Papers.arxiv_2205_15840.indepNum_boxProd_top`, `Papers.arxiv_2205_15840.distIndepNum_mul_le_boxProd`, `Papers.arxiv_2205_15840.distIndepNum_boxProd_le_min`, `Papers.arxiv_2205_15840.distIndepNum_boxProd_pathGraph_even`, `Papers.arxiv_2205_15840.distIndepNum_boxProd_eq_mul_iff`, `Papers.arxiv_2205_15840.distIndepNum_boxProd_top_fin_two_cycleGraph` |
| Section 4: Tensor product (`P₂ × P₃`, `prop:tensorproductgraphdistance2`, `cor:tensorproductgraphdistance3`, `thm:product_graphs_tensor_lower_bound`, even-`k` Remark) | `Papers/arxiv_2205_15840/TensorProduct.lean` | `Papers.arxiv_2205_15840.not_connected_pathGraph_two_tensorProd_three`, `Papers.arxiv_2205_15840.reachable_tensorProd_iff`, `Papers.arxiv_2205_15840.edist_tensorProd`, `Papers.arxiv_2205_15840.edist_tensorProd_le_iff`, `Papers.arxiv_2205_15840.max_edist_le_edist_tensorProd`, `Papers.arxiv_2205_15840.distIndepNum_mul_le_tensorProd`, `Papers.arxiv_2205_15840.distIndepNum_tensorProd_pathGraph_even` |
| Section 5: Lexicographic product (`thm:independence_number_lexicographic_product`, `K₂ · 2K₁`, `prop:disjoint_union`, `prop:lexicographicproductgraphdistance`, `thm:product_graphs_lexicographic`) | `Papers/arxiv_2205_15840/LexicographicProduct.lean` | `Papers.arxiv_2205_15840.indepNum_lexProd`, `Papers.arxiv_2205_15840.distIndepNum_top_fin_two_lexProd_bot_fin_two_ne`, `Papers.arxiv_2205_15840.distIndepNum_disjointUnion`, `Papers.arxiv_2205_15840.edist_lexProd`, `Papers.arxiv_2205_15840.edist_lexProd_degree`, `Papers.arxiv_2205_15840.isolatedCount`, `Papers.arxiv_2205_15840.distIndepNum_lexProd`, `Papers.arxiv_2205_15840.distIndepNum_lexProd_witness` |
| Section 6: Concluding remarks (`rem:product_graphs_relation`, complete-graph strong tightness, `P₃, K_{1,3}` separation, $\chi_k(G)$ product bounds) | `Papers/arxiv_2205_15840/ConcludingRemarks.lean` | `Papers.arxiv_2205_15840.distIndepNum_product_chain`, `Papers.arxiv_2205_15840.distIndepNum_strongProd_top_eq_mul`, `Papers.arxiv_2205_15840.distIndepNum_tensorProd_lt_boxProd_pathThree_starFour`, `SimpleGraph.distChromaticNum`, `Papers.arxiv_2205_15840.card_prod_le_min_distIndepNum_mul_distChromaticNum_boxProd`, `Papers.arxiv_2205_15840.card_prod_le_lexProd_distIndepNum_mul_distChromaticNum`, `Papers.arxiv_2205_15840.joint_product_bounds_witness` |

## Verification

- Build: `lake build`
- Linters: `lake exe runLinter --no-build`
- Module system: `lake env .lake/build/bin/module-system 'Papers.arxiv_2205_15840'`
