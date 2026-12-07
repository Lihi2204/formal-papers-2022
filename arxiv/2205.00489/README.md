# Arrowhead and Diamond Diameters (`arXiv:2205.00489v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Dominique Désérable,
*Arrowhead and Diamond Diameters* (`arXiv:2205.00489v1`,
`ADD_arXiv.tex`), proved entirely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Arrowhead and Diamond Diameters*
- **Author(s)**: Dominique Désérable (Institut National des Sciences Appliquées, Rennes, France)
- **Copyright**: Copyright © 2022 Dominique Désérable (retained by the author under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2205.00489](https://arxiv.org/abs/2205.00489) (`arXiv:2205.00489v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source material is licensed as-is and without warranties, as
  stated in Section 5 of the CC BY 4.0 license
  ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2205_00489/`,
  `Papers/arxiv_2205_00489.lean`, and `README.md` are an AI-generated Lean 4
  formalization adapted from the source preprint. Mathematical definitions, statements, and proofs
  have been translated and formalized in Lean 4. No endorsement by or affiliation with the original
  author is implied.

## Formalization Notes

None.

## Scope and Module Structure

- Umbrella module: [`Papers/arxiv_2205_00489.lean`](Papers/arxiv_2205_00489/Umbrella.lean)
  (`'Papers.arxiv_2205_00489'`, all declarations in `namespace Papers.arxiv_2205_00489`).
- Mathematical carriers:
  - Vertex group $G_n = \mathbb{Z}_{2^n} \times \mathbb{Z}_{2^n}$ (`ZMod (2 ^ n) × ZMod (2 ^ n)`)
    and recursive dilation subgroups $G_{n,k} = 2^k \cdot G_{n-k}$ via `TauCeti`'s
    `ZMod.mulCastHom`.
  - Undirected Cayley graphs $\mathcal{AT}_n = \mathcal{DT}_n = \mathcal{T}_n$ constructed via
    Mathlib's `SimpleGraph.addCayley` with metric, diameter, and vertex-transitivity via
    `SimpleGraph.dist`, `SimpleGraph.diam`, and `SimpleGraph.IsVertexTransitive`.
  - Directed Cayley digraphs $\overrightarrow{\mathcal{AT}}_n$ and
    $\overrightarrow{\mathcal{DT}}_n$ constructed via `Digraph.cayley` (`PaperLib`) with
    directed metric, distance layers, and diameter via `Digraph.dist`, `Digraph.distLayer`, and
    `Digraph.diam`.

| Module | Source section (`ADD_arXiv.tex`) | Key Lean declarations |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2205_00489/Defs.lean) | Section 2 (Definitions 2.1–2.2) | `Vertex`, `s1`, `s2`, `s3`, `t1`, `t2`, `t3`, `arrowheadGenPos`, `arrowheadGenNeg`, `arrowheadGen`, `diamondGenPos`, `diamondGenNeg`, `diamondGen`, `arrowheadDigraph`, `diamondDigraph`, `arrowheadGraph`, `diamondGraph`, `torusGraph`, `dilationHom`, `dilationSubgroup`, `dilationArrowheadGenPos`, `dilationDiamondGenPos`, `dilationArrowheadGen`, `dilationArrowheadDigraph`, `dilationDiamondDigraph`, `dilationTorusGraph`, `torusAntipodals`, `arrowheadAntipodals`, `diamondAntipodals` |
| [`Structure.lean`](Papers/arxiv_2205_00489/Structure.lean) | Section 2 (Definitions 2.1–2.2, Eqs. (1)–(2)) | `card_vertex`, `sqrt_card_vertex`, `vertex_eq_smul_s2_add_smul_s3`, `diamondGen_eq_arrowheadGen`, `diamondGraph_eq_arrowheadGraph`, `diamondGraphIsoArrowheadGraph`, `isVertexTransitive_arrowheadDigraph`, `isVertexTransitive_diamondDigraph`, `isVertexTransitive_torusGraph`, `outDegree_arrowheadDigraph`, `inDegree_arrowheadDigraph`, `outDegree_diamondDigraph`, `inDegree_diamondDigraph`, `arcCount_arrowheadDigraph`, `arcCount_diamondDigraph`, `degree_torusGraph`, `card_edgeFinset_torusGraph`, `dilationSubgroup_zero`, `dilationSubgroup_self`, `image_dilationHom_arrowheadGenPos`, `image_dilationHom_diamondGenPos`, `image_dilationHom_arrowheadGen`, `dilationArrowheadDigraphIso`, `dilationDiamondDigraphIso`, `dilationTorusGraphIso`, `closure_dilationArrowheadGenPos`, `closure_nsmul_arrowheadGenPos`, `closure_nsmul_diamondGenPos`, `closure_nsmul_arrowheadGen` |
| [`NonOriented.lean`](Papers/arxiv_2205_00489/NonOriented.lean) | Section 3.1 (Lemmas 3.1–3.2, Proposition 3.1) | `torusGraph_connected`, `dist_torusGraph_eq_formula`, `dist_torusGraph_of_le`, `diam_torusGraph_eq_seq`, `diam_torusGraph_zero`, `diam_torusGraph_odd`, `diam_torusGraph_even`, `diam_torusGraph_add_pred`, `diam_torusGraph_sub_two`, `three_mul_diam_torusGraph_odd`, `three_mul_diam_torusGraph_even`, `diam_torusGraph_real_odd`, `diam_torusGraph_real_even` |
| [`AntipodalCycles.lean`](Papers/arxiv_2205_00489/AntipodalCycles.lean) | Section 3.2 (Definition 3.1, Propositions 3.2–3.3, Corollary 3.1) | `omegaTriple`, `omegaA`, `omegaB`, `omegaC`, `omegaSet`, `omegaSet1`, `omegaSet2`, `omegaBarA`, `omegaBarB`, `omegaBarC`, `omegaBarSet`, `omegaBarSet1`, `omegaBarSet2`, `omegaTriple_succ_odd`, `omegaTriple_succ_even`, `omegaSet_zero`, `omegaSet_one`, `omegaSet2_eq_dilation_omegaSet1`, `omega_isThreeCycle`, `omegaA_eq_odd`, `omegaB_eq_odd`, `omegaC_eq_odd`, `omegaA_eq_even`, `omegaB_eq_even`, `omegaC_eq_even`, `omegaBarB_eq_odd`, `omegaBarC_eq_even`, `omegaBarA_eq_swap`, `omegaBarB_eq_swap`, `omegaBarC_eq_swap`, `omegaBarSet_eq_swap_image`, `omegaBarSet_eq_neg_image`, `omegaSet_fst_lt_snd`, `omegaBarSet_one_eq`, `ncard_omegaSet`, `ncard_omegaBarSet`, `disjoint_omegaSet_omegaBarSet`, `ncard_omegaSet_union_omegaBarSet` |
| [`Antipodals.lean`](Papers/arxiv_2205_00489/Antipodals.lean) | Section 3.2 (Definition 3.1, Corollary 3.2) | `omegaBarSet1_two_eq`, `torusAntipodals_eq_odd`, `torusAntipodals_eq_even`, `omegaSet_subset_torusAntipodals`, `omegaSet1_subset_torusAntipodals_of_even`, `disjoint_omegaSet_omegaSet1`, `ncard_omegaSet1`, `ncard_omegaBarSet1`, `ncard_torusAntipodals_zero`, `ncard_torusAntipodals_one`, `ncard_torusAntipodals_two`, `ncard_torusAntipodals_odd_of_gt_two`, `ncard_torusAntipodals_even_of_gt_two` |
| [`Oriented.lean`](Papers/arxiv_2205_00489/Oriented.lean) | Section 4.1 (Lemma 4.1, Proposition 4.1) | `isStronglyConnected_arrowheadDigraph`, `dist_arrowheadDigraph_eq_formula`, `dist_arrowheadDigraph_of_le`, `diam_arrowheadDigraph_zero`, `diam_arrowheadDigraph_succ`, `diam_arrowheadDigraph`, `diam_arrowheadDigraph_real`, `arrowheadAntipodals_eq`, `omegaSet_subset_arrowheadAntipodals`, `ncard_arrowheadAntipodals_zero`, `ncard_arrowheadAntipodals_one`, `ncard_arrowheadAntipodals_of_gt_one` |
| [`OrientedDiamond.lean`](Papers/arxiv_2205_00489/OrientedDiamond.lean) | Section 4.2 (Proposition 4.2) | `isStronglyConnected_diamondDigraph`, `dist_diamondDigraph`, `ncard_diamondDistLayer`, `ncard_diamondDistLayer_set`, `diam_diamondDigraph`, `diam_diamondDigraph_real`, `ncard_diamondAntipodals_zero`, `ncard_diamondAntipodals`, `ncard_diamondAntipodals_pow`, `ncard_diamondAntipodals_real` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2205_00489'
```
