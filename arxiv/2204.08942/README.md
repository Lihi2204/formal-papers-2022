# Formalization of *The Binary Rank of Circulant Block Matrices* (`arxiv-2204.08942`)

- **Authors**: Ishay Haviv and Michal Parnas
- **Source**: `circulant_block.tex` (`arXiv:2204.08942v2`)
- **Umbrella module**: `Papers/arxiv_2204_08942.lean` (`Papers.arxiv_2204_08942`)

## Source & Attribution

- **Title**: *The Binary Rank of Circulant Block Matrices*
- **Author(s)**: Ishay Haviv, Michal Parnas
- **Copyright**: Copyright © 2022 Ishay Haviv, Michal Parnas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.08942 (`arXiv:2204.08942v2`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete, `sorry`-free Lean 4 formalization of *The Binary Rank of
Circulant Block Matrices* (`arXiv:2204.08942v2`), built on shared `{0, 1}`-matrix, binary rank,
and circulant matrix foundations in `PaperLib.LinearAlgebra.Matrix.BinaryRank` and
`Mathlib.LinearAlgebra.Matrix.Circulant`. All paper declarations live inside
`namespace Papers.arxiv_2204_08942` across eight modules:

- **`Papers/arxiv_2204_08942/CirculantBlocks.lean`**:
  circulant `{0, 1}`-matrices $D_{n, k}$ (`Papers.arxiv_2204_08942.circulantZeros`) and
  $(k_1, \dots, k_m ; n_1, \dots, n_m)$ circulant block diagonal matrices
  (`Papers.arxiv_2204_08942.circulantBlockDiag`), Ingleton's polynomial-gcd linear rank formula
  (`rank_circulantZeros_sub`, `rank_circulantZeros`), full binary rank via diagonal isolation sets
  (`binaryRank_circulantZeros_sub`), Ryser's complement rank criterion recall
  (`rank_eq_rank_zoComplement_iff`), regular block-diagonal complement rank invariance
  (`rank_eq_rank_zoComplement_blockDiagonal'`), and linear rank formulas for circulant block
  diagonal matrices and their complements.
- **`Papers/arxiv_2204_08942/TwoRegularStructure.lean`**:
  single-block matrices (`HasSingleBlock`), single-block irreducibility of `2`-regular circulant
  blocks (`hasSingleBlock_circulantZeros_sub_two`), and Breuer's permutation decomposition of
  finite nonempty `2`-regular `{0, 1}`-matrices into $(2 ; n_1, \dots, n_m)$ circulant block
  diagonal matrices (`exists_fin_submatrix_equiv_circulantBlockDiag_two`,
  `exists_submatrix_equiv_circulantBlockDiag_two`).
- **`Papers/arxiv_2204_08942/GeneralUpperBound.lean`**:
  the special rectangle-partition families $\mathcal{M}_{t, r}$ (`MemSpecialRectFamily`), block
  matrices with off-diagonal ones (`blockOffDiagOnes`), and the general block-merging upper bound
  (`binaryRank_blockOffDiagOnes_le`,
  `binaryRank_le_of_diag_memSpecialRectFamily_of_offDiag_eq_one`).
- **`Papers/arxiv_2204_08942/UpperBounds.lean`**:
  membership of $D_{n, 0}$, $D_{n, n}$, and $D_{n, k}$ ($0 < k < n$) in $\mathcal{M}_{t, r}$
  (`memSpecialRectFamily_circulantZeros_zero_and_self`, `memSpecialRectFamily_circulantZeros`),
  the general upper bound on the binary rank of the complement of a circulant block diagonal matrix
  (`binaryRank_zoComplement_circulantBlockDiag_le`), and the explicit construction of $k$-regular
  (and in particular $2$-regular) `{0, 1}`-matrices with binary rank $r$ and strictly smaller
  complement binary rank (`exists_isZeroOneRegular_binaryRank_and_zoComplement_le`,
  `exists_isZeroOneRegular_two_binaryRank_and_zoComplement_le`).
- **`Papers/arxiv_2204_08942/BlockBalance.lean`**:
  residue-class row and column sequences (`rectRowSeq`, `rectColSeq`, `IsRowBalancedInBlock`,
  `IsColBalancedInBlock`), linear-independence lower bounds
  (`rank_add_le_of_linearIndependent_rectRowSeq`, `rank_add_le_of_linearIndependent_rectColSeq`),
  and non-balance lower bounds (`rank_add_one_le_of_not_isRowBalancedInBlock`,
  `rank_add_one_le_of_not_isColBalancedInBlock`, `rank_add_one_le_of_not_balancedInBlock`).
- **`Papers/arxiv_2204_08942/WeightObstruction.lean`**:
  the rational block-weight divisibility obstruction (`rank_add_one_le_of_rect_weight_ne`) and its
  divisibility and uniform-regularity specializations (`exists_weight_comb_iff_exists_int_of_dvd`,
  `rank_add_one_le_of_rect_weight_not_int_mul`, `exists_weight_comb_const_iff_ncard_mul_eq`,
  `rank_add_one_le_of_ncard_mul_ne`).
- **`Papers/arxiv_2204_08942/LowerBounds.lean`**:
  strict linear-rank versus binary-rank separation theorems for circulant block diagonal
  complements and $D_{n, k}$ (`rank_add_one_le_binaryRank_of_eq_add_gcd`,
  `rank_add_one_le_or_exists_rect_weight_lt`, `rank_add_one_le_binaryRank_of_dvd`,
  `rank_add_one_le_binaryRank_of_dvd_gcd_of_lt_rank`, `rank_add_one_le_binaryRank_of_gcd_eq`,
  `min_rank_add_one_le_binaryRank_circulantZeros`, `min_rank_add_one_le_binaryRank_of_prime_sub`),
  together with compiling counterexample disproofs for two boundary omissions documented in
  [Formalization Notes](#formalization-notes).
- **`Papers/arxiv_2204_08942/TwoRegular.lean`**:
  binary rank and complement binary rank of `2`-regular `{0, 1}`-matrices
  (`binaryRank_and_zoComplement_circulantBlockDiag_two`,
  `exists_circulantBlockDiag_two_and_binaryRank`), exact complement binary rank for all-even and
  odd-total-size families (`binaryRank_zoComplement_circulantBlockDiag_two_of_even`,
  `binaryRank_zoComplement_circulantBlockDiag_two_of_odd`), the universal lower bound
  $\lceil 3r / 4 \rceil + 1$ for $r \ge 4$
  (`ceil_three_mul_div_four_add_one_le_binaryRank_zoComplement`), and the `IsLeast`
  characterization of the minimum complement binary rank
  (`isLeast_binaryRank_zoComplement_of_isZeroOneRegular_two`).

## Source Correspondence

All declarations below reside in `namespace Papers.arxiv_2204_08942`.

| Source item (`circulant_block.tex`, `v2`) | Lean declaration(s) |
| :--- | :--- |
| `\label{eq:rank_D_n_k}` | `circulantZeros`, `rank_circulantZeros` |
| `\label{def:circ_block}` (Def. 1.1) | `circulantBlockDiag`, `isZeroOneRegular_circulantBlockDiag_const` |
| `\label{thm:upper_new_ki}` (Thm. 1.2) | `binaryRank_zoComplement_circulantBlockDiag_le` |
| `\label{thm:gap_kIntro}` (Thm. 1.3) | `exists_isZeroOneRegular_binaryRank_and_zoComplement_le`, `exists_isZeroOneRegular_two_binaryRank_and_zoComplement_le` |
| `\label{thm:2-regIntro}` (Thm. 1.4) | `exists_circulantBlockDiag_two_and_binaryRank`, `binaryRank_and_zoComplement_circulantBlockDiag_two` |
| `\label{thm:2-regular}` (Thm. 1.5) | `ceil_three_mul_div_four_add_one_le_binaryRank_zoComplement` |
| `\label{thm:ki_divides_ni+1}` (Thm. 1.6) | `rank_add_one_le_binaryRank_of_dvd` |
| `\label{thm:D_n_k}` (Thm. 1.7) | `min_rank_add_one_le_binaryRank_circulantZeros` |
| `\label{lemma:realrank_D}` (Lem. 2.1) | `rank_circulantZeros_sub` |
| `\label{lemma:isolation}` (Lem. 2.2) | `binaryRank_circulantZeros_sub` |
| `\label{lemma:rank_ki}` (Lem. 2.3) | `rank_eq_rank_zoComplement_blockDiagonal'` |
| `\label{lemma:Ingle}` (Lem. 2.4) | `rank_eq_rank_zoComplement_iff` (recalling `Matrix.rank_eq_rank_zoComplement_iff`) |
| `\label{lemma:rank_M_comp}` (Lem. 2.5) | `rank_circulantBlockDiag_and_zoComplement`, `rank_circulantBlockDiag`, `rank_zoComplement_circulantBlockDiag` |
| `\label{lemma:2-reg-rankR}` (Lem. 2.6) | `rank_circulantBlockDiag_two` |
| `\label{lemma:2-reg-structure}` (Lem. 2.7) | `HasSingleBlock`, `exists_submatrix_equiv_circulantBlockDiag_two`, `exists_fin_submatrix_equiv_circulantBlockDiag_two` |
| `\label{def:M_t,r}` (Def. 3.1) | `MemSpecialRectFamily` |
| `\label{thm:upper_M_t,r}` (Thm. 3.2) | `binaryRank_blockOffDiagOnes_le`, `binaryRank_le_of_diag_memSpecialRectFamily_of_offDiag_eq_one` |
| `\label{lemma:DinM}` (Lem. 3.3) | `memSpecialRectFamily_circulantZeros_zero_and_self`, `memSpecialRectFamily_circulantZeros` |
| Def. 4.1 (Row/Col Sequences) | `rectRowSeq`, `rectColSeq`, `IsRowBalancedInBlock`, `IsColBalancedInBlock` |
| `\label{lemma:lin_ind+1}` (Lem. 4.2) | `rank_add_le_of_linearIndependent_rectRowSeq`, `rank_add_le_of_linearIndependent_rectColSeq` |
| `\label{cor:balanced+1}` (Cor. 4.3) | `rank_add_one_le_of_not_isRowBalancedInBlock`, `rank_add_one_le_of_not_isColBalancedInBlock`, `rank_add_one_le_of_not_balancedInBlock` |
| `\label{lemma:divides+1}` (Lem. 4.4) | `rank_add_one_le_of_rect_weight_ne` |
| `\label{remark:lemma_common_k}` (Rem. 4.5) | `exists_weight_comb_iff_exists_int_of_dvd`, `rank_add_one_le_of_rect_weight_not_int_mul`, `exists_weight_comb_const_iff_ncard_mul_eq`, `rank_add_one_le_of_ncard_mul_ne` |
| `\label{thm:ni=ki+di}` (Thm. 4.6) | `rank_add_one_le_binaryRank_of_eq_add_gcd`, `erratum_thm_ni_eq_ki_add_di_counterexample` |
| `\label{lemma:weighted_rec}` (Lem. 4.7) | `rank_add_one_le_or_exists_rect_weight_lt` |
| `\label{thm:common_k_d}` (Thm. 4.8) | `rank_add_one_le_binaryRank_of_dvd_gcd_of_lt_rank` |
| `\label{thm:common_k_d_same}` (Thm. 4.9) | `rank_add_one_le_binaryRank_of_gcd_eq` |
| `\label{thm:prime}` (Thm. 4.10) | `min_rank_add_one_le_binaryRank_of_prime_sub`, `erratum_thm_prime_counterexample` |
| `\label{thm:2_even}` (Thm. 5.1) | `binaryRank_zoComplement_circulantBlockDiag_two_of_even` |
| `\label{thm:2_even_odd}` (Thm. 5.2) | `binaryRank_zoComplement_circulantBlockDiag_two_of_odd` |
| `\label{cor:2-regular}` (Cor. 5.3) | `isLeast_binaryRank_zoComplement_of_isZeroOneRegular_two` |

## Formalization Notes

Two boundary-case hypotheses in Section 4.2 of `arXiv:2204.08942v2` (`circulant_block.tex`) admit finite counterexamples under the stated hypotheses alone and are formalized with both compiling counterexamples and sharp repaired theorems under standard Lean axioms in `Papers/arxiv_2204_08942/LowerBounds.lean`:

1. **Positivity condition $k_j > 0$ on the witness block in `\label{thm:ni=ki+di}` (Theorem 4.6, `circulant_block.tex:807-823`, `arXiv:2204.08942v2`):**
   Taking $m = 1$, $k_1 = 0$, and $n_1 = 2$ satisfies $n_1 \ge k_1 \ge 0$, $n_1 = k_1 + \gcd(n_1, k_1)$, and $\gcd(n_1, k_1) = 2 > 1$, yet the single diagonal block of $\overline{M}$ is $D_{2, 2} = 0$, so $M$ is the $2 \times 2$ all-ones matrix with $\mathrm{rank}_{\mathrm{bin}}(M) = 1 = \mathrm{rank}_{\mathbb{R}}(M)$. Line 822 of the proof uses pairwise distinctness of the rows of block $j$, which holds iff $0 < k_j < n_j$.
   - **Disproof (`0` sorry, standard Lean axioms):** `Papers.arxiv_2204_08942.erratum_thm_ni_eq_ki_add_di_counterexample`.
   - **Sharp repair:** `Papers.arxiv_2204_08942.rank_add_one_le_binaryRank_of_eq_add_gcd` adds `hkj : 0 < k j` on the witness block `j` (while keeping `k i ≤ n i` with `k i = 0` permitted for `i ≠ j`).
2. **Distinct-rows condition ($k = 1 \lor \forall i,\, k < n_i$) in `\label{thm:prime}` (Theorem 4.10, `circulant_block.tex:919-928`, `arXiv:2204.08942v2`):**
   Taking $m = 2$, $k = 2$, and $n_1 = n_2 = 2$ satisfies $n_i \ge k > 0$ and $n - k = 2$ prime, with $\mathrm{rank}_{\mathbb{R}}(M) = 2$ and $\min(\mathrm{rank}_{\mathbb{R}}(M) + 1, n) = 3$, whereas $M$ consists of two $2 \times 2$ off-diagonal all-ones blocks and has $\mathrm{rank}_{\mathrm{bin}}(M) = 2 < 3$. Line 927 invokes row distinctness of the $(n - k)$-regular matrix $M$, which fails precisely when $k \ge 2$ and $n_i = k$ for some block $i$.
   - **Disproof (`0` sorry, standard Lean axioms):** `Papers.arxiv_2204_08942.erratum_thm_prime_counterexample`.
   - **Sharp repair:** `Papers.arxiv_2204_08942.min_rank_add_one_le_binaryRank_of_prime_sub` adds `hdist : k = 1 ∨ ∀ i, k < n i` (necessary and sufficient for row and column distinctness).
