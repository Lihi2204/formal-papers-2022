# Eigenvalue Bounds for Saddle-Point Systems with Singular Leading Blocks (`arXiv:2205.15430v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Susanne Bradley and Chen Greif, *Eigenvalue Bounds for Saddle-Point Systems with Singular Leading Blocks* (`arXiv:2205.15430v1`).

## Formalization Notes

None.

All formalizable statements in compiled Sections 1–3 of `eig22-arxiv.tex` (`arXiv:2205.15430v1`) hold under the paper's standing assumptions.

## Source & Attribution

- **Title**: Eigenvalue Bounds for Saddle-Point Systems with Singular Leading Blocks
- **Authors**: Susanne Bradley, Chen Greif
- **Copyright**: Copyright © 2022 the authors (retained under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2205.15430](https://arxiv.org/abs/2205.15430) (`arXiv:2205.15430v1`, `eig22-arxiv.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided without warranties (see Section 5 of the [CC BY 4.0 legal code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv-2205.15430/` and `Papers/arxiv-2205.15430.lean`, together with `README.md`, are an AI-generated formalization adapted from the source preprint, translating its mathematical definitions, theorem statements, and proofs into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all formalizable definitions, lemmas, theorems, corollaries, and analytical examples in the compiled active text of `eig22-arxiv.tex` (`arXiv:2205.15430v1`), specifically Sections 1–3 (Introduction through Section 3.2):

- All proofs are checked under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` and no additional axioms.
- Sections 4–5 (Numerical experiments and Conclusions) report numerical experiments on pre-assembled Maxwell and TOMLAB QP 17 matrices and concluding remarks, and contain no formal theorem, lemma, or corollary environments.

## Module Structure & Source Correspondence

All Lean declarations below reside in `namespace Papers.arxiv_2205_15430`.

| Source location | Mathematical content | Lean file | Key Lean declarations |
|:--- |:--- |:--- |:--- |
| Section 1 (Introduction, Eq. (2)) | Saddle-point block matrix, extremal eigenvalues/singular values, range/kernel duality, invertibility criterion, minimum principal angle | [`SpectralDefs.lean`](Papers/arxiv_2205_15430/SpectralDefs.lean) | `saddleBlockMatrix`, `augSaddleBlockMatrix`, `PosSemidef.minPosEigenvalue`, `PosSemidef.isUnit_saddleBlockMatrix_iff_disjoint_ker`, `minPrincipalAngle`, `cos_minPrincipalAngle_rangeSubspace_eq_l2OpNorm_transpose_mul` |
| Section 2 (Lemma 1) | Rusten–Winther two-interval spectral enclosure `I⁻ ∪ I⁺` and singular simplification | [`GeneralAugmentation.lean`](Papers/arxiv_2205_15430/GeneralAugmentation.lean) | `rwNegLower`, `rwNegUpper`, `rwPosLower`, `rwPosUpper`, `PosSemidef.mem_spectrum_saddleBlockMatrix_union`, `PosSemidef.rwNegLower_eq_neg_l2OpNorm_of_not_isUnit`, `PosSemidef.rwPosLower_eq_zero_of_not_isUnit` |
| Section 2 (Eq. (3)) | Motivating `3 × 3` singular-block example, cubic characteristic roots, and limits as `b₂ → 0⁺, 1⁻` | [`GeneralAugmentation.lean`](Papers/arxiv_2205_15430/GeneralAugmentation.lean) | `motivatingA`, `motivatingB`, `motivatingK`, `exists_roots_motivatingK`, `motivatingMinPosEig`, `tendsto_motivatingMinPosEig_nhdsGT_zero`, `tendsto_motivatingMinPosEig_nhdsLT_one` |
| Section 2 (Lemma 2, Eq. (5)) | Augmented saddle-point inverse difference identity | [`GeneralAugmentation.lean`](Papers/arxiv_2205_15430/GeneralAugmentation.lean) | `inv_saddleBlockMatrix_eq_inv_augSaddleBlockMatrix_add` |
| Section 2 (Theorem 3, Eq. (6)) | Block Schur-complement inverse factorization and general augmentation lower bound | [`GeneralAugmentation.lean`](Papers/arxiv_2205_15430/GeneralAugmentation.lean) | `inv_saddleBlockMatrix_eq_schur_blocks`, `inv_saddleBlockMatrix_eq_schur_sub`, `dotProduct_inv_saddleBlockMatrix_le`, `PosSemidef.pos_eigenvalue_ge_min_of_aug_posDef`, `PosSemidef.pos_eigenvalue_ge_min_of_posSemidef_aug`, `PosSemidef.pos_eigenvalue_ge_min_smul_one` |
| Section 3.1 (Theorem 4, Lemma 5) | Reduced eigendecomposition and SVD, `A_γ = P Σ Pᵀ`, Gram eigenvalue `1 - cos(θ_min)`, and lowest-rank `A_γ` bound | [`LowestRankAugmentation.lean`](Papers/arxiv_2205_15430/LowestRankAugmentation.lean) | `PosSemidef.exists_reduced_eigendecomp`, `HasFullRowRank.exists_reduced_svd`, `minEigenvalue_fromCols_transpose_mul_self`, `PosSemidef.exists_aug_decomp_and_rho_eq`, `PosSemidef.minEigenvalue_add_smul_ge_rho_mul_min`, `PosSemidef.minEigenvalue_add_smul_ge_one_sub_cos` |
| Section 3.1 (Theorem 6, Corollary 7) | Positive-eigenvalue lower bound for `rank(A) = n - m` (range and kernel forms) | [`LowestRankAugmentation.lean`](Papers/arxiv_2205_15430/LowestRankAugmentation.lean) | `PosSemidef.pos_eigenvalue_ge_of_rank_eq_sub`, `PosSemidef.pos_eigenvalue_ge_ker_of_rank_eq_sub`, `lowestRank_finThree_finTwo_witness` |
| Section 3.2 (Eqs. (12)–(13), Theorem 8) | Spectral splitting `A = A_{n-m}^{\max} + A_m^{\min}`, Loewner comparison, and general rank-deficient bound (`n - m ≤ rank(A) ≤ n`) | [`GeneralRankAugmentation.lean`](Papers/arxiv_2205_15430/GeneralRankAugmentation.lean) | `spectralCutMatrix`, `spectralTopMatrix`, `spectralBottomMatrix`, `spectralTopMatrix_add_spectralBottomMatrix`, `PosSemidef.minEigenvalue_add_le_add_of_posSemidef`, `PosSemidef.pos_eigenvalue_ge_of_subset`, `PosSemidef.pos_eigenvalue_ge_of_rank_ge_sub`, `PosSemidef.pos_eigenvalue_ge_ker_of_rank_ge_sub` |
| Section 3.2 Remark (`n = 3, m = 2`) | Exact spectrum `{α, 1, (1 + √5)/2}`, vanishing bound (`θ̃_min = 0`) for `S = {0}`, and tight bound `α` for `S = {1}` | [`GeneralRankAugmentation.lean`](Papers/arxiv_2205_15430/GeneralRankAugmentation.lean) | `remarkA`, `remarkB`, `remarkK`, `pos_spectrum_remarkK_eq`, `remarkK_top_eigenvector_in_range_transpose`, `remarkK_alt_subset_tight_bound` |

The umbrella module [`Papers/arxiv-2205.15430.lean`](Papers/arxiv_2205_15430/) re-exports all four modules.

## Building & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2205_15430'
```
