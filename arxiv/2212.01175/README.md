# Flip Graphs for Matrix Multiplication (`arXiv:2212.01175`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Manuel Kauers and Jakob Moosbauer, *"Flip Graphs for Matrix Multiplication"* (`arXiv:2212.01175`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem or conjecture axioms.

## Source & Attribution

- **Title**: *Flip Graphs for Matrix Multiplication*
- **Author(s)**: Manuel Kauers, Jakob Moosbauer
- **Copyright**: Copyright © 2022 Manuel Kauers, Jakob Moosbauer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.01175 (`arXiv:2212.01175v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This package formalizes all mathematical definitions, lemmas, propositions, theorems, corollaries, algebraic identities, and explicit schemes stated in `main.tex`:

- **Section 2**: matrix multiplication tensor $\mathcal{M}_{n,m,p}$, rank-one 3-tensors, tensor rank, matrix multiplication schemes (Definition 1), Strassen's rank-7 `(2, 2, 2)` scheme over arbitrary fields, the 3-to-2 reduction identity, reducibility (Definition 2), rank reduction from reducibility (Proposition 3, proved unconditionally over every field $K$, both infinite and finite), de Groote's symmetry group with its three-generator characterization for square formats $(n, n, n)$, and equivariance of rank, reducibility, and reductions.
- **Section 3**: flips (Definition 4), reversibility and symmetry equivariance of flips, Lemma 5, Lemma 6 (, generalized by omitting redundant $\Gamma^{(3)}, \Gamma^{(4)} \neq 0$ hypotheses), Theorem 7 (, generalized by omitting redundant nonzero hypotheses), flip graphs, bounded-rank subgraphs, and rank levels (Definition 8), weak connectedness of the $(n, m, p)$-flip graph over every field $K$ (Theorem 9, ), and completeness of flips over $\mathbb{Z}_2$ for irreducible schemes differing in two tensors (Corollary 10, , requiring irreducibility of only one scheme).
- **Section 4**: irreducibility of the standard $(n, m, p)$ scheme over arbitrary fields, the characteristic-2 flip triangle property, the unique-neighbor property of the standard $(2, 2, 2)$ scheme in the bounded flip graph of rank at most $8$ over $\mathbb{Z}_2$, and the explicit rank-8 $(2, 2, 2)$ scheme over $\mathbb{Z}_2$ with zero neighbors in the bounded flip graph of rank at most $8$ (proving disconnectedness of the bounded graph).
- **Section 5**: equivalence between matrix multiplication schemes and solutions of the cubic Brent equations.
- **Upstream integration**: `Papers.arxiv_2212_01175.Defs` includes an explicit equivalence bridge (`tensorCoord_matrixMulTensor_eq_cslib_mm` and `tensorRank_matrixMulTensor_le_iff_cslibRank`) to `CslibFrontier.Foundations.LinearAlgebra.Tensor.Basic`.

Sections 4–5 also report empirical C/SAT random-walk experiments (heuristic Algorithms 1 and 2, component statistics for $(2, 2, 2)$ and $(3, 3, 3)$, Hensel lifting, and Table 1 rank records whose explicit schemes are hosted externally on GitHub rather than in the paper source), and Section 6 lists six open research questions; these empirical search procedures, externally hosted schemes, and open questions are not formalized.

## Modules

- `Papers/arxiv_2212_01175.lean`: root export module re-exporting all submodules below.
- `Papers/arxiv_2212_01175/TensorAlgebra.lean`: contractions, rank-one 3-tensors, tensor rank, Lemma 5, Lemma 6, and Theorem 7.
- `Papers/arxiv_2212_01175/Defs.lean`: `matrixMulTensor`, coordinate functionals, Brent equations, `CslibFrontier` bridge, `MatrixMulScheme`, `standardScheme`, `IsReducible`, `MultisetCollapse`, `IsReduction`, `IsFlip`, and characteristic-2 flip triangles.
- `Papers/arxiv_2212_01175/Symmetry.lean`: sandwich, cyclic, and transposition automorphisms, `symmetryGroup`, three-generator theorem for `(n, n, n)`, `MulAction` on schemes, and symmetry invariance of rank, reducibility, reductions, and flips.
- `Papers/arxiv_2212_01175/Reduction.lean`: Section 2 reduction identity, reduction existence from reducibility, factor-splitting reductions, and Proposition 3 (over both infinite and finite fields).
- `Papers/arxiv_2212_01175/FlipGraph.lean`: `SchemeOrbit`, `FlipEdge`, `ReductionEdge`, `FlipGraphAdj`, `undirectedFlipGraph`, `boundedFlipGraph`, `flipGraphLevel`, and Theorem 9 (`flipGraph_weaklyConnected`).
- `Papers/arxiv_2212_01175/Completeness.lean`: Corollary 10 (`isFlip_of_irreducible_diff_two_zmod2`).
- `Papers/arxiv_2212_01175/Examples.lean`: Strassen's rank-7 `(2, 2, 2)` scheme, irreducibility of standard schemes, and the unique-neighbor theorem for `standardScheme (ZMod 2) 2 2 2`.
- `Papers/arxiv_2212_01175/IsolatedScheme.lean`: the explicit isolated rank-8 `(2, 2, 2)` scheme over `ZMod 2`, disconnectedness of `boundedFlipGraph (ZMod 2) 2 2 2 8`, and joint non-vacuity witnesses for the main results.

## Mapping from Source Results to Lean Declarations

All Lean declarations live in namespace `Papers.arxiv_2212_01175`.

| Paper item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Strassen's `(2, 2, 2)` rank-7 scheme (L195–204) | `strassenScheme`, `strassenScheme_rank`, `tensorRank_matrixMulTensor_two_le` |
| Definition 1: $\mathcal{M}_{n,m,p}$, rank-one tensor, tensor rank, scheme (L214–231) | `matrixMulTensor`, `IsRankOne`, `tensorRank`, `MatrixMulScheme`, `MatrixMulScheme.rank`, `standardScheme` |
| Section 2 3-to-2 reduction example (L238–243) | `reduction_example_identity` |
| Definition 2: reducible scheme (L248–259) | `IsReducibleAB`, `IsReducible` |
| Proposition 3: rank `r - 1` scheme from reducibility (L261–264) | `exists_scheme_rank_sub_one_of_isReducible`, `exists_isReduction_of_isReducible` |
| Section 2 symmetry group & three generators (L288–305) | `symmetryGroup`, `symmetryGroup_eq_closure_three_generators`, `isReducible_smul_iff`, `isReduction_smul_iff` |
| Definition 4: flip, reversibility & equivariance (L321–343) | `IsFlipA`, `IsFlip`, `isFlip_symm`, `isFlip_smul_iff` |
| Lemma 5: 2-term 3-tensor uniqueness (L353–372) | `eq_pair_of_sum_tprod_eq_of_finrank_eq_two` |
| Lemma 6: 2-term 2-tensor span invariance (L404–414) | `span_eq_of_sum_tmul_eq`, `ne_zero_of_sum_tmul_eq` |
| Theorem 7: 2-tensor replacement structure (L432–453) | `two_tensor_replacement_structure` |
| Definition 8: flip graph, bounded-rank subgraph, rank level (L490–505) | `SchemeOrbit`, `FlipEdge`, `ReductionEdge`, `FlipGraphAdj`, `undirectedFlipGraph`, `boundedFlipGraph`, `flipGraphLevel` |
| Section 3 factor splitting (L514–518) | `isReduction_of_splitC`, `isReduction_of_splitB` |
| Theorem 9: weak connectedness of flip graph (L522–526) | `flipGraph_weaklyConnected` |
| Corollary 10: completeness of flips over $\mathbb{Z}_2$ (L561–564) | `isFlip_of_irreducible_diff_two_zmod2` |
| Section 4 unique neighbor of standard `(2, 2, 2)` scheme over $\mathbb{Z}_2$ (L606–608) | `standardScheme_not_isReducible`, `canonicalFlip222`, `standardScheme_two_unique_neighbor` |
| Section 4 isolated rank-8 `(2, 2, 2)` scheme over $\mathbb{Z}_2$ (L615–626) | `isolatedScheme222`, `isolatedScheme222_rank`, `isolatedScheme222_isolated`, `boundedFlipGraph_two_eight_not_connected` |
| Section 4 flip triangle property in char 2 (L675–677) | `isFlipA_triangle` |
| Section 5 Brent equations equivalence (L757–764) | `sum_eq_matrixMulTensor_iff_brent` |
| Non-degenerate joint non-vacuity witnesses | `witness_lemma5_lemma6_theorem7`, `witness_proposition3`, `witness_theorem9`, `witness_corollary10` |
