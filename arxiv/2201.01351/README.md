# Quadratic Embedding Constants of Path Graphs (`arXiv:2201.01351`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization using standard Lean axioms of:

> Wojciech Młotkowski, *Quadratic embedding constants of path graphs*, Linear Algebra and its Applications **644** (2022), 95–107 (`arXiv:2201.01351v2`, staged in `qecforpathscorrectedtry.tex`).

All paper-specific declarations are placed inside `namespace Papers.arxiv_2201_01351`.

## Source & Attribution

- **Title**: *Quadratic embedding constants of path graphs*
- **Author(s)**: Wojciech Młotkowski
- **Copyright**: Copyright © 2022 Wojciech Młotkowski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.01351 (`arXiv:2201.01351v2`); DOI: https://doi.org/10.1016/j.laa.2022.02.037; Linear Algebra and its Applications **644** (2022), 95–107
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Terminology Note

Młotkowski explicitly defines a real symmetric matrix to be "positive definite" when all of its eigenvalues are nonnegative (`qecforpathscorrectedtry.tex`, line 103), which corresponds to `Matrix.PosSemidef` in Mathlib across both finite (`Fin n`) and infinite (`ℕ`, `ℕ+`) index types.

## Architecture & Source Mapping

All modules below reside in `Papers/arxiv_2201_01351/` and export declarations inside `namespace Papers.arxiv_2201_01351`, building directly on PaperLib's `PaperLib.Combinatorics.DistanceSpectrum.EuclideanEmbedding`:

| Source item (`qecforpathscorrectedtry.tex`) | Module | Principal Lean declarations (`Papers.arxiv_2201_01351`) |
|:--- |:--- |:--- |
| General QEC definition (Eq. (1)), Schoenberg–Obata embedding, and Obata–Zakiyyah eigenvalue bounds (Section 1, lines 52–74) | `QuadraticEmbedding.lean` | `distEigenvalues`, `zeroOneFinsupp`, `distQuadForm`, `qecSet`, `erealQuadraticEmbeddingConstant`, `quadraticEmbeddingConstant`, `quadraticEmbeddingConstant_eq_qec`, `isConditionallyNegDef_distanceMatrix_iff_exists_hilbert_embedding`, `isConditionallyNegDef_distanceMatrix_iff_erealQuadraticEmbeddingConstant_nonpos`, `isConditionallyNegDef_distanceMatrix_iff_quadraticEmbeddingConstant_nonpos`, `distEigenvalues_one_le_quadraticEmbeddingConstant`, `connected_quadraticEmbeddingConstant_lt_distEigenvalues_zero` |
| Ruzieh–Powers $\lambda_2(P_n)$ formula (Section 1, lines 83–96) | `DistanceSpectrum.lean`, `PathGraphs.lean` | `pathOddSecondEigenAngle`, `isGreatest_pathOddSecondEigenAngle`, `distEigenvalues_one_pathGraph_of_odd`, `distEigenvalues_one_pathGraph_of_even`, `distEigenvalues_one_pathGraph` |
| Matrix characterization (Eq. (2)) & $\mathrm{QEC}(P_n) \le -1/2$ (Section 1, lines 98–104; Section 4, lines 548–550) | `PathGraphs.lean` | `quadraticEmbeddingConstant_pathGraph_le_iff_posSemidef_two_smul`, `isLeast_posSemidef_two_smul_minShiftDiag_pathGraph`, `isLeast_posSemidef_minShiftDiag_pathGraph`, `quadraticEmbeddingConstant_pathGraph_lt_neg_half`, `quadraticEmbeddingConstant_pathGraph_le_neg_half` |
| Theorem 1.1 & Eq. (3) (Section 1, lines 108–115; Section 4, lines 547–551) | `PathGraphs.lean` | `quadraticEmbeddingConstant_pathGraph`, `qec_pathGraph`, `erealQuadraticEmbeddingConstant_pathGraph`, `distEigenvalues_one_pathGraph_eq_quadraticEmbeddingConstant_of_even`, `distEigenvalues_one_pathGraph_lt_quadraticEmbeddingConstant_of_odd`, `distEigenvalues_one_pathGraph_eq_quadraticEmbeddingConstant_iff_even` |
| Corollary 1.2: $\mathrm{QEC}(\mathbb{N}) = \mathrm{QEC}(\mathbb{Z}) = -1/2$ (Section 1, lines 117–123) | `PathGraphs.lean` | `quadraticEmbeddingConstant_natLineGraph`, `quadraticEmbeddingConstant_intLineGraph`, `erealQuadraticEmbeddingConstant_natLineGraph`, `erealQuadraticEmbeddingConstant_intLineGraph`, `quadraticEmbeddingConstant_hasse_nat`, `quadraticEmbeddingConstant_hasse_int`, `erealQuadraticEmbeddingConstant_hasse_nat`, `erealQuadraticEmbeddingConstant_hasse_int` |
| Auxiliary polynomials $S_n(a, b; t)$ (Eq. (4)) & Proposition 2.1 (Eqs. (5)–(6), lines 138–159) | `Polynomials.lean` | `mlotkowskiS`, `degree_mlotkowskiS_le`, `coeff_mlotkowskiS_self`, `mlotkowskiS_eq_sum`, `eval_mlotkowskiS_eq_sum`, `coe_eval_mlotkowskiS_eq`, `eval_mlotkowskiS_eq_sqrt_of_gt`, `eval_mlotkowskiS_neg_quarter` |
| Polynomials $W_n(t)$ (Eq. (7)) & Proposition 2.2 (Eqs. (8)–(9), lines 164–211) | `Polynomials.lean` | `mlotkowskiW`, `mlotkowskiW_eq_mlotkowskiS`, `eval_mlotkowskiW_eq_eval_mlotkowskiS`, `coe_eval_mlotkowskiW_eq`, `eval_mlotkowskiW_eq_sqrt_of_gt` |
| Proposition 2.3 trigonometric products (Eqs. (10)–(13), lines 221–229) | `Polynomials.lean` | `mlotkowskiS_two_one_eq_prod`, `mlotkowskiS_one_half_eq_prod`, `mlotkowskiS_one_one_eq_prod`, `mlotkowskiS_three_one_eq_prod` |
| Lemma 2.4 (Eq. (14), lines 269–274), threshold $t_n$ (Eq. (15)), & Lemma 2.5 (lines 293–305) | `Polynomials.lean` | `mlotkowskiS_two_one_mul_sub`, `mlotkowskiThreshold`, `eval_mlotkowskiS_two_one_signs_of_between_thresholds`, `eval_mlotkowskiS_two_one_signs_of_threshold_lt` |
| Proposition 2.6 (Eqs. (16)–(17), lines 317–332) | `Polynomials.lean` | `mlotkowskiS_one_add_one`, `mlotkowskiS_one_add_one_eq_sum`, `coe_eval_mlotkowskiS_one_add_one_eq`, `eval_mlotkowskiS_one_add_one_eq_sqrt_of_gt`, `eval_mlotkowskiS_one_add_one_neg_quarter` |
| Matrices $A_n(s, t)$, $A_\infty(s, t)$ (Eq. (18)) & Theorem 3.1 (Eqs. (19)–(20), lines 345–369) | `Matrices.lean` | `minShiftDiag`, `infMinShiftDiag`, `pnatMinShiftDiag`, `minShiftDiag_posSemidef_mono`, `infMinShiftDiag_posSemidef_mono`, `det_minShiftDiag`, `posSemidef_minShiftDiag_iff` |
| $\det A_n(t, t) = W_n(t)$ (Eq. (22)) & Corollary 3.2: real roots of $S_n(1, s_0+1; t)$ (lines 429–438) | `Matrices.lean` | `det_minShiftDiag_same`, `splits_mlotkowskiS_one_add_one`, `im_eq_zero_of_aeval_mlotkowskiS_one_add_one_eq_zero` |
| Theorem 3.3 (lines 443–463) | `Matrices.lean` | `posSemidef_minShiftDiag_same_iff`, `posSemidef_minShiftDiag_neg_half_iff`, `posSemidef_minShiftDiag_zero_iff`, `posSemidef_minShiftDiag_two_mul_iff` |
| Theorem 3.4 (lines 485–536) | `Matrices.lean` | `posSemidef_infMinShiftDiag_iff`, `posSemidef_pnatMinShiftDiag_iff`, `posSemidef_four_smul_infMinShiftDiag_neg_half_neg_quarter` |
| Explicit maximizer $\mathbf{x}_n$ (Eq. (23)) & Proposition 4.1 (Eqs. (24)–(25), lines 553–634) | `DistanceSpectrum.lean`, `PathGraphs.lean` | `pathQecMaximizer`, `sum_pathQecMaximizer_eq_zero`, `sum_sq_pathQecMaximizer`, `sum_abs_sub_mul_pathQecMaximizer`, `sum_icc_abs_sub_mul_pathQecMaximizer`, `normedPathQecMaximizer`, `distQuadForm_normedPathQecMaximizer_eq_quadraticEmbeddingConstant`, `distanceMatrix_mulVec_pathQecMaximizer_eq_distEigenvalues_one_of_even` |
