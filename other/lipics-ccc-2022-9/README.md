# Subrank and Optimal Reduction of Scalar Multiplications to Generic Tensors (`lipics-ccc-2022-9`)

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.CCC.2022.9`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Harm Derksen, Visu Makam, and Jeroen Zuiddam,
*Subrank and Optimal Reduction of Scalar Multiplications to Generic Tensors* (LIPIcs CCC 2022).

## Source & Attribution

- **Title**: *Subrank and Optimal Reduction of Scalar Multiplications to Generic Tensors*
- **Author(s)**: Harm Derksen, Visu Makam, Jeroen Zuiddam
- **Copyright**: Copyright © Harm Derksen, Visu Makam, Jeroen Zuiddam (retained under CC BY 4.0).
- **Source**: `lipics-ccc-2022-9`; DOI: https://doi.org/10.4230/LIPIcs.CCC.2022.9; LIPIcs CCC 2022
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Axioms

All 29 numbered theorems, propositions, lemmas, and corollaries are formalized completely under standard Lean axioms using the algebraic-geometry and tensor-subrank libraries in `PaperLib` (`PaperLib.LinearAlgebra.PiTensorProduct.Subrank`, `PaperLib.AlgebraicGeometry.Variety.{AffineZariski,Constructible,FiberDimension,DominantJacobian}`).

## Module Structure

- [`Papers/lipics-ccc-2022-9.lean`](Papers/lipics_ccc_2022_9/) — Umbrella module re-exporting all sections.
- [`Papers/lipics-ccc-2022-9/Defs.lean`](Papers/lipics_ccc_2022_9/Defs.lean) — Core definitions: bilinear-map reduction preorder and subrank (§1.1), support coordinates `SupportCoord`, tangent space `tangentSupportSpace` ($Y_r$), polynomial parametrization `subrankMapPoly` ($\psi_r$) and differential `dPsi`, slice-lifted subspaces `sliceLift` ($\mathcal{W}[i]$), diagonal support subspace `diagSupportSubspace` ($W_r$), decomposition parameter classes `IsDecompParam` ($\mathcal{C}$) and `HasGenericTensorDecomp` ($\mathcal{S}$), and coordinate direct sum `coordDirectSum`.
- [`Papers/lipics-ccc-2022-9/UpperBounds.lean`](Papers/lipics_ccc_2022_9/UpperBounds.lean) — Bilinear-to-tensor equivalence (§1.1) and Section 2 upper bounds: Lemma 10, Proposition 9, Lemma 11, Proposition 12, Theorem 5, and Theorem 2.
- [`Papers/lipics-ccc-2022-9/Differential.lean`](Papers/lipics_ccc_2022_9/Differential.lean) — Section 3 differential characterization: Jacobian bridge, Lemma 14 (+ char-0 converse), Lemma 15, Corollary 16 (+ char-0 converse), Lemma 17, Lemma 18, Corollary 19, Proposition 20, Theorem 13, and Theorem 21 (+ char-0 converse).
- [`Papers/lipics-ccc-2022-9/Decomposition.lean`](Papers/lipics_ccc_2022_9/Decomposition.lean) — Section 4.1 Zariski-openness characterization (`hasGenericTensorDecomp_iff_exists_submodules`), `PiTensorProduct.singleSlotInsertEquiv` bridge, and closure properties of $\mathcal{S}$.
- [`Papers/lipics-ccc-2022-9/DirectSumDecomp.lean`](Papers/lipics_ccc_2022_9/DirectSumDecomp.lean) — Lemma 25 (direct sum construction on $\mathcal{S}$) with column-indexed and iterated forms (`lemma_25_at`, `lemma_25_sum`).
- [`Papers/lipics-ccc-2022-9/RecursiveDecomp.lean`](Papers/lipics_ccc_2022_9/RecursiveDecomp.lean) — Section 4.2 recursive decompositions: explicit $(2,2,2)/(0,3,1)$ base case, Lemma 26, Theorem 7, Lemma 22, negative 2-tensor remark (`not_matrix_slice_decomp`), Lemma 23 (blow-up), Lemma 27, and Theorem 8.
- [`Papers/lipics-ccc-2022-9/MainResults.lean`](Papers/lipics_ccc_2022_9/MainResults.lean) — Theorems 24, 3, 6, 4, 1, 29, 28, strict non-additivity (`subrank_not_additive`), and unconditional complex witness `witness_main_complex`.

## Statement Coverage (1:1 Correspondence)

| Source item | Source location | Lean declaration (`Papers.lipics_ccc_2022_9.*`) |
| --- | --- | --- |
| Theorem 1 | `paper.md:90` | `theorem_1` |
| Theorem 2 | `paper.md:102` | `theorem_2`, `theorem_2_real` |
| Theorem 3 | `paper.md:106` | `theorem_3`, `upper_lower_additive_gap` |
| Theorem 4 | `paper.md:116` | `theorem_4` |
| Theorem 5 | `paper.md:122` | `theorem_5`, `theorem_5_nat`, `theorem_5_natSub` |
| Theorem 6 | `paper.md:126` | `theorem_6`, `theorem_6_explicit` |
| Theorem 7 | `paper.md:141` | `theorem_7` (plus `not_matrix_slice_decomp`, `paper.md:149`) |
| Theorem 8 | `paper.md:157` | `theorem_8`, `theorem_8_piTensorProduct` |
| Proposition 9 | `paper.md:308` | `proposition_9`, `proposition_9_general` |
| Lemma 10 | `paper.md:333` | `lemma_10`, `lemma_10_general` |
| Lemma 11 | `paper.md:370` | `lemma_11`, `lemma_11_general` |
| Proposition 12 | `paper.md:374` | `proposition_12`, `proposition_12_int`, `proposition_12_general` |
| Theorem 13 | `paper.md:442` | `theorem_13`, `theorem_13_mat`, `theorem_13_general` |
| Lemma 14 | `paper.md:479` | `lemma_14`, `lemma_14_converse`, `lemma_14_general`, `lemma_14_converse_general` |
| Lemma 15 | `paper.md:492` | `lemma_15`, `lemma_15_general` |
| Corollary 16 | `paper.md:506` | `corollary_16`, `corollary_16_converse`, `corollary_16_general`, `corollary_16_converse_general` |
| Lemma 17 | `paper.md:522` | `lemma_17`, `lemma_17_general` |
| Lemma 18 | `paper.md:532` | `lemma_18`, `lemma_18_general` |
| Corollary 19 | `paper.md:548` | `corollary_19`, `corollary_19_general` |
| Proposition 20 | `paper.md:558` | `proposition_20`, `proposition_20_general` |
| Theorem 21 | `paper.md:595` | `theorem_21`, `theorem_21_converse` |
| Lemma 22 | `paper.md:629` | `lemma_22` |
| Lemma 23 | `paper.md:633` | `lemma_23`, `lemma_23_decomp`, `lemma_23_general` |
| Theorem 24 | `paper.md:637` | `theorem_24`, `theorem_24_general` |
| Lemma 25 | `paper.md:664` | `lemma_25`, `lemma_25_at`, `lemma_25_sum` |
| Lemma 26 | `paper.md:693` | `lemma_26` |
| Lemma 27 | `paper.md:761` | `lemma_27` |
| Theorem 28 | `paper.md:838` | `theorem_28`, `subrank_not_additive` |
| Theorem 29 | `paper.md:844` | `theorem_29` |

## Formalization Notes

- **Theorem 21 hypothesis (`paper.md:595`)**: The OCR-extracted source Markdown prints `n_i = r < r^2` where the mathematical hypothesis is `n_i - r ≤ r^2` (matching Theorem 13 at `paper.md:442`); both directions of `theorem_21` and `theorem_21_converse` are formalized under `r ≤ n_i` and `n_i - r ≤ r^2`.
- **Prose remark after Theorem 21 (`paper.md:603`)**: The informal prose states "smallest number $r$"; as Theorem 21 gives an equivalence for `Q(n_1, n_2, n_3) ≥ r`, the generic subrank is the largest such $r$.
- **Theorem 24 monotonicity (`paper.md:637`)**: When $n - 3d > (3d)^2$, Theorem 13 applies directly to the truncated cubic format $m = 3d + 3d^2 \le n$, and `theorem_24` (similarly `theorem_24_general`) then concludes `Q(n, n, n) ≥ Q(m, m, m) ≥ 3d` via monotonicity of generic subrank (`PiTensorProduct.genericSubrank_mono_of_le`).
- **Lemma 18 proof index (`paper.md:543`) and Lemma 26 base orientation (`paper.md:695–716`)**: In `paper.md:543`, the index $L_i$ in $\sum_t a_{it} L_i$ stands for $L_t$; in `paper.md:695–716`, the explicit $(2,2,2)$ witness constructs $W_1[1] + W_3[3]$ (i.e., column dimensions `(3, 0, 1)`), which yields `(0, 3, 1)` by column permutation (`hasGenericTensorDecomp_permute`).
