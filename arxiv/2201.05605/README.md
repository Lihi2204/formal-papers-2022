# Formalization of arXiv:2201.05605 — *On the number of star-shaped classes in optimal colorings of Kneser graphs*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Hamid Reza Daneshpajouh, *On the number of star-shaped classes in optimal colorings of Kneser graphs*, *Journal of Graph Theory* (2023), [arXiv:2201.05605](https://arxiv.org/abs/2201.05605)
- **Source**: `main.tex`
- **Root umbrella**: `Papers/arxiv_2201_05605.lean` (`Papers.arxiv_2201_05605`)
- **`PaperLib` foundations reused**:
  - `PaperLib.Combinatorics.SimpleGraph.Kneser`: `SimpleGraph.kneserGraph`, adjacency and bot boundary theorems
  - `PaperLib.Combinatorics.SimpleGraph.Schrijver.Chromatic`: Lovász's Kneser chromatic number theorem (`SimpleGraph.chromaticNumber_kneserGraph_fin`), proved via Borsuk–Ulam (`PaperLib.Topology.BorsukUlam.OctahedralTucker`) and Gale's hemisphere lemma
- **Verification**: `0` errors, `0` warnings, `0` `sorry`s, standard Lean axioms only.

## Formalization Notes

All theorems, lemmas, corollaries, and remarks in `main.tex`
(*On the number of star-shaped classes in optimal colorings of Kneser graphs*, Hamid Reza
Daneshpajouh) hold faithfully as mathematically intended. Minor typographical and boundary
notes in the source prose (not affecting mathematical truth):

- In `main.tex` (line 232), Corollary 1 has a typographical slip reading `"complete tripartite
  K_{l,m}"`, whereas the introduction (line 117) and proof (line 235) specify the complete
  bipartite graph `K_{l,m}` (`K_{A,B}`). Moreover, when `m = 0` (`l = n - 2`), the triangle
  edge `{v₂, v₃}` is placed in `A` rather than the empty part `B`.
- Corollary 2 holds in full generality for all `k + l + m = Nat.card V - 3` without requiring
  `6 ≤ Nat.card V` or `1 ≤ k, l, m` (falling back to an empty-domain copy when `Nat.card V ≤ 3`).
- The combined sharpness remark derives `3 ≤ n` directly from `1 ≤ k, l, m` and `k + l + m = n - 2`.

## Source & Attribution

- **Title**: *On the number of star-shaped classes in optimal colorings of Kneser graphs*
- **Author(s)**: Hamid Reza Daneshpajouh
- **Source**: [https://arxiv.org/abs/2201.05605](https://arxiv.org/abs/2201.05605) (latest arXiv record: [`arXiv:2201.05605v2`](https://arxiv.org/abs/2201.05605v2), 2022-02-07)
- **Copyright**: Copyright © 2022 Hamid Reza Daneshpajouh (retained by the original author(s) / copyright holder(s) under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2201_05605.lean` and `Papers/arxiv_2201_05605/**/*.lean`) and accompanying `README.md` are a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, lemmas, and theorems were translated into Lean 4 declarations with machine-checked proofs (and any formalization discrepancies recorded in `## Formalization Notes`). Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Mathematical Overview & Highlights

1. **`ST`-Partitions, Line-Graph Complement Bridge & Local Optimal Lemmas (`STPartition.lean`)**:
   - Defines canonical predicates and structures on `Mathlib` / `PaperLib` graph carriers inside `Papers.arxiv_2201_05605`: `IsStarShaped`, `Coloring.IsOptimal`, `Copy.IsColorful`, `nonStarShapedColorClasses`, `STPart`, and `STPartition`.
   - Builds the explicit graph isomorphism `kneserGraphTwoIsoComplLineGraphTop V : kneserGraph V 2 ≃g (⊤ : SimpleGraph V).lineGraphᶜ` (`main.tex:130`), maps `ST`-partitions to proper colorings (`STPartition.toColoring`) and vice versa (`STPartition.ofColoring`, `STPartition.ofKneserColoring`), and proves that non-star-shaped color classes of `C : (kneserGraph V 2).Coloring α` are in cardinality-preserving bijection with the triangle parts of `STPartition.ofKneserColoring C` (`STPartition.ofKneserColoring_triangles_encard`).
   - Proves Lemma 1 (`STPartition.eq_of_isStarCenter_of_triangle_mem`: at most one vertex of each triangle in an optimal `ST`-partition of a finite graph is a star center) and Lemma 2 (`STPartition.isStarCenter_of_not_inAnyTriangle_of_two_adj`).
2. **Optimal `ST`-Partitions of Complete Graphs (`CompleteGraphST.lean`)**:
   - Proves `chromaticNumber_compl_lineGraph_top` and `STPartition.parts_encard_of_isOptimal_top` (`= Nat.card V - 2` when `3 ≤ Nat.card V`) via `kneserGraphTwoIsoComplLineGraphTop` and `chromaticNumber_kneserGraph_fin_two`.
   - Formalizes Theorem 1 (`STPartition.triangles_encard_le_one_of_isOptimal_top` and `STPartition.triangles_encard_eq_one_of_isOptimal_top` + `Fin n` specializations) by strong induction on `Nat.card V` via vertex deletion (`deleteVertex`), handling both two-triangle configurations (`Disjoint` vs single shared vertex) and `≥ 3` triangles (via edge counting `3 * (n - 2) = n.choose 2`), together with the `4 ≤ Nat.card V` dichotomy showing no vertex of the unique triangle is a star center while every vertex outside it is a star center (`STPartition.partOfEdge_isStarAt_of_mem_triangle_of_not_mem`).
   - Includes non-vacuity boundary witnesses on `Fin 3` (`exists_optimal_stPartition_top_fin_three`) and `Fin 4` (`exists_optimal_stPartition_top_fin_four_dichotomy`).
3. **Remark Coloring & Sharpness for Complete Tripartite Subgraphs (`RemarkColoring.lean`)**:
   - Proves `chromaticNumber_kneserGraph_fin_two` for all `3 ≤ n` (combining `kneserGraph (Fin 3) 2 = ⊥` with `chromaticNumber_kneserGraph_fin`), defines the symmetric edge coloring `remarkEdgeColor` and induced optimal `(n - 2)`-coloring `remarkColoring`, proves every cycle in `⊤ : SimpleGraph (Fin n)` repeats an edge color (`exists_ne_edges_remarkEdgeColor_eq_of_isCycle`, `not_nodup_map_remarkEdgeColor_of_isCycle`), and deduces via `SimpleGraph.IsAcyclic.ncard_edgeSet_add_one_le_card` that no copy of `K_{k, l, m}` with `1 ≤ k, l, m` and `k + l + m = n - 2` is colorful (`not_injective_remarkColoring_completeTripartite`).
4. **Question 1 (`k = 2`), Corollaries 1 & 2, and Joint Non-Vacuity Witnesses (`ColorfulSubgraphs.lean`)**:
   - Resolves Aisenberg et al.'s Question 1 negatively for `k = 2`: `nonStarShapedColorClasses_encard_le_one_of_isOptimal`, `nonStarShapedColorClasses_encard_eq_one_of_isOptimal`, `nonStarShapedColorClasses_encard_eq_one_of_fin_sub_two`, and `not_one_lt_nonStarShapedColorClasses_of_fin_sub_two`.
   - Proves Corollary 1 (`exists_colorful_copy_completeBipartiteGraph_kneserGraph`, covering `n = 3`, `m = 0`, and `1 ≤ m`), Corollary 2 generalized to all `k + l + m = Nat.card V - 3` (`exists_colorful_copy_completeTripartite_kneserGraph`), and the combined sharpness Remark theorem (`exists_isOptimal_coloring_not_isColorful_completeTripartite`).
   - Verifies joint intended-domain non-vacuity simultaneously at `n = 3`, the Petersen graph `KG(5, 2)`, and `KG(6, 2)` (`exists_joint_nonvacuity_witness_fin_{three,five,six}`).

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Module(s) | Key Declarations (`Papers.arxiv_2201_05605.*`) |
|:--- |:--- |:--- |
| Abstract & Intro Question 1 (`k = 2`, lines 86–92, 104–117) | `STPartition.lean`, `ColorfulSubgraphs.lean` | `IsStarShaped`, `Coloring.IsOptimal`, `Copy.IsColorful`, `nonStarShapedColorClasses`, `nonStarShapedColorClasses_encard_le_one_of_isOptimal`, `nonStarShapedColorClasses_encard_eq_one_of_fin_sub_two`, `not_one_lt_nonStarShapedColorClasses_of_fin_sub_two` |
| Sec. 2, `(H.lineGraph)ᶜ` / `ST`-partition bridge (lines 129–131) | `STPartition.lean` | `STPart`, `STPartition`, `kneserGraphTwoIsoComplLineGraphTop`, `STPartition.toColoring`, `STPartition.ofColoring`, `STPartition.ofKneserColoring`, `STPartition.ofKneserColoring_triangles_encard` |
| Sec. 2, Lemma 1 (lines 135–141) | `STPartition.lean` | `STPartition.eq_of_isStarCenter_of_triangle_mem` |
| Sec. 2, Lemma 2 (lines 143–148) | `STPartition.lean` | `STPartition.isStarCenter_of_not_inAnyTriangle_of_two_adj` |
| Sec. 2, Theorem 1 (lines 152–229) | `CompleteGraphST.lean` | `STPartition.parts_encard_of_isOptimal_top`, `STPartition.triangles_encard_le_one_of_isOptimal_top`, `STPartition.triangles_encard_eq_one_of_isOptimal_top`, `STPartition.triangles_encard_eq_one_of_isOptimal_top_fin`, `STPartition.partOfEdge_isStarAt_of_mem_triangle_of_not_mem` |
| Sec. 2, Corollary 1 (`\mathcal{K}_{l, m}`, lines 231–241) | `ColorfulSubgraphs.lean` | `exists_colorful_copy_completeBipartiteGraph_kneserGraph`, `exists_colorful_copy_completeBipartiteGraph_kneserGraph_fin` |
| Sec. 2, Corollary 2 (`\mathcal{K}_{k, l, m}`, lines 243–254) | `ColorfulSubgraphs.lean` | `exists_colorful_copy_completeTripartite_kneserGraph`, `exists_colorful_copy_completeTripartite_kneserGraph_fin` |
| Sec. 2, Sharpness Remark (lines 256–268) | `RemarkColoring.lean`, `ColorfulSubgraphs.lean` | `chromaticNumber_kneserGraph_fin_two`, `remarkEdgeColor`, `remarkColoring`, `remarkColoring_colorClasses_encard`, `exists_ne_edges_remarkEdgeColor_eq_of_isCycle`, `not_injective_remarkColoring_completeTripartite`, `exists_isOptimal_coloring_not_isColorful_completeTripartite` |

## Formalization Context

- `main.tex:232` writes `"complete tripartite \mathcal{K}_{l,m}"` as a copy-paste typographical slip for `"complete bipartite \mathcal{K}_{l,m}"` (confirmed by Introduction line 117 and proof line 235 `\mathcal{K}_{A,B}`). The bipartite theorem statement is true for all `l + m = n - 2` (`n ≥ 3`), including `m = 0` (`l = n - 2`, covered in `ColorfulSubgraphs.lean` by placing `{v₂, v₃}` in `A`). See `## Formalization Notes`.
