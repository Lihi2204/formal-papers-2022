# Formalization of *The Binary Rank of Circulant Block Matrices* (`arxiv-2204.08942`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Ishay Haviv and Michal Parnas
- **Source**: `circulant_block.tex` (`arXiv:2204.08942v2`)
- **Modules**: `Papers/arxiv_2204_08942/*.lean` (`namespace Papers.arxiv_2204_08942`)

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
| Section 1, $D_{n,k}$ rank equation (`circulant_block.tex:208-213`) | `circulantZeros`, `rank_circulantZeros` |
| Definition 1.1 (`circulant_block.tex:224-228`) | `circulantBlockDiag`, `isZeroOneRegular_circulantBlockDiag_const` |
| Theorem 1.2 (`circulant_block.tex:234-239, 569-574`) | `binaryRank_zoComplement_circulantBlockDiag_le` |
| Theorem 1.3 (`circulant_block.tex:242-247, 595-608`) | `exists_isZeroOneRegular_binaryRank_and_zoComplement_le`, `exists_isZeroOneRegular_two_binaryRank_and_zoComplement_le` |
| Theorem 1.4 (`circulant_block.tex:253-258, 612-631`) | `exists_circulantBlockDiag_two_and_binaryRank`, `binaryRank_and_zoComplement_circulantBlockDiag_two` |
| Theorem 1.5 (`circulant_block.tex:263-266, 970-1004`) | `ceil_three_mul_div_four_add_one_le_binaryRank_zoComplement` |
| Theorem 1.6 (`circulant_block.tex:273-278, 858-873`) | `rank_add_one_le_binaryRank_of_dvd` |
| Theorem 1.7 (`circulant_block.tex:282-284, 910-915`) | `min_rank_add_one_le_binaryRank_circulantZeros` |
| Lemma 2.1 (`circulant_block.tex:311-313`) | `rank_circulantZeros_sub` |
| Lemma 2.2 (`circulant_block.tex:316-325`) | `binaryRank_circulantZeros_sub` |
| Lemma 2.3 (`circulant_block.tex:339-360`) | `rank_eq_rank_zoComplement_blockDiagonal'` |
| Lemma 2.4 (`circulant_block.tex:344-350`) | `rank_eq_rank_zoComplement_iff` (recalling `Matrix.rank_eq_rank_zoComplement_iff`) |
| Lemma 2.5 (`circulant_block.tex:367-383`) | `rank_circulantBlockDiag_and_zoComplement`, `rank_circulantBlockDiag`, `rank_zoComplement_circulantBlockDiag` |
| Lemma 2.6 (`circulant_block.tex:386-397`) | `rank_circulantBlockDiag_two` |
| Lemma 2.7 (`circulant_block.tex:404-423`) | `HasSingleBlock`, `exists_submatrix_equiv_circulantBlockDiag_two`, `exists_fin_submatrix_equiv_circulantBlockDiag_two` |
| Definition 3.1 (`circulant_block.tex:433-441`) | `MemSpecialRectFamily` |
| Theorem 3.2 (`circulant_block.tex:459-494`) | `binaryRank_blockOffDiagOnes_le`, `binaryRank_le_of_diag_memSpecialRectFamily_of_offDiag_eq_one` |
| Figure 1 (`circulant_block.tex:499-533`) | `zoComplement_circulantBlockDiag_rat_witness` |
| Lemma 3.3 (`circulant_block.tex:539-564`) | `memSpecialRectFamily_circulantZeros_zero_and_self`, `memSpecialRectFamily_circulantZeros` |
| Definition 4.1 (`circulant_block.tex:641-648`) | `rectRowSeq`, `rectColSeq`, `IsRowBalancedInBlock`, `IsColBalancedInBlock` |
| Lemma 4.2 (`circulant_block.tex:653-693`) | `rank_add_le_of_linearIndependent_rectRowSeq`, `rank_add_le_of_linearIndependent_rectColSeq` |
| Corollary 4.3 (`circulant_block.tex:695-705`) | `rank_add_one_le_of_not_isRowBalancedInBlock`, `rank_add_one_le_of_not_isColBalancedInBlock`, `rank_add_one_le_of_not_balancedInBlock` |
| Lemma 4.4 (`circulant_block.tex:710-790`) | `rank_add_one_le_of_rect_weight_ne` |
| Remark 4.5 (`circulant_block.tex:792-800`) | `exists_weight_comb_iff_exists_int_of_dvd`, `rank_add_one_le_of_rect_weight_not_int_mul`, `exists_weight_comb_const_iff_ncard_mul_eq`, `rank_add_one_le_of_ncard_mul_ne` |
| Theorem 4.6 (`circulant_block.tex:807-823`) | `rank_add_one_le_binaryRank_of_eq_add_gcd`, `erratum_thm_ni_eq_ki_add_di_counterexample` |
| Lemma 4.7 (`circulant_block.tex:827-853`) | `rank_add_one_le_or_exists_rect_weight_lt` |
| Theorem 4.8 (`circulant_block.tex:877-891`) | `rank_add_one_le_binaryRank_of_dvd_gcd_of_lt_rank` |
| Theorem 4.9 (`circulant_block.tex:895-906`) | `rank_add_one_le_binaryRank_of_gcd_eq` |
| Theorem 4.10 (`circulant_block.tex:919-928`) | `min_rank_add_one_le_binaryRank_of_prime_sub`, `erratum_thm_prime_counterexample` |
| Theorem 5.1 (`circulant_block.tex:935-943`) | `binaryRank_zoComplement_circulantBlockDiag_two_of_even` |
| Theorem 5.2 (`circulant_block.tex:946-966`) | `binaryRank_zoComplement_circulantBlockDiag_two_of_odd` |
| Corollary 5.3 (`circulant_block.tex:1007-1010`) | `isLeast_binaryRank_zoComplement_of_isZeroOneRegular_two` |

## Formalization Notes

Two boundary-case hypotheses in Section 4.2 of `arXiv:2204.08942v2` (`circulant_block.tex`) admit finite counterexamples under the stated hypotheses alone and are formalized with both compiling counterexamples and sharp repaired theorems under standard Lean axioms in `Papers/arxiv_2204_08942/LowerBounds.lean`:

1. **Positivity condition $k_j > 0$ on the witness block in Theorem 4.6 (`circulant_block.tex:807-823`, `arXiv:2204.08942v2`):**
   Taking $m = 1$, $k_1 = 0$, and $n_1 = 2$ satisfies $n_1 \ge k_1 \ge 0$, $n_1 = k_1 + \gcd(n_1, k_1)$, and $\gcd(n_1, k_1) = 2 > 1$, yet the single diagonal block of $\overline{M}$ is $D_{2, 2} = 0$, so $M$ is the $2 \times 2$ all-ones matrix with $\mathrm{rank}_{\mathrm{bin}}(M) = 1 = \mathrm{rank}_{\mathbb{R}}(M)$. Line 822 of the proof uses pairwise distinctness of the rows of block $j$, which holds iff $0 < k_j < n_j$.
   - **Disproof (`0` sorry, standard Lean axioms):** `Papers.arxiv_2204_08942.erratum_thm_ni_eq_ki_add_di_counterexample`.
   - **Sharp repair:** `Papers.arxiv_2204_08942.rank_add_one_le_binaryRank_of_eq_add_gcd` adds `hkj : 0 < k j` on the witness block `j` (while keeping `k i ≤ n i` with `k i = 0` permitted for `i ≠ j`).
2. **Distinct-rows condition ($k = 1 \lor \forall i,\, k < n_i$) in Theorem 4.10 (`circulant_block.tex:919-928`, `arXiv:2204.08942v2`):**
   Taking $m = 2$, $k = 2$, and $n_1 = n_2 = 2$ satisfies $n_i \ge k > 0$ and $n - k = 2$ prime, with $\mathrm{rank}_{\mathbb{R}}(M) = 2$ and $\min(\mathrm{rank}_{\mathbb{R}}(M) + 1, n) = 3$, whereas $M$ consists of two $2 \times 2$ off-diagonal all-ones blocks and has $\mathrm{rank}_{\mathrm{bin}}(M) = 2 < 3$. Line 927 invokes row distinctness of the $(n - k)$-regular matrix $M$, which fails precisely when $k \ge 2$ and $n_i = k$ for some block $i$.
   - **Disproof (`0` sorry, standard Lean axioms):** `Papers.arxiv_2204_08942.erratum_thm_prime_counterexample`.
   - **Sharp repair:** `Papers.arxiv_2204_08942.min_rank_add_one_le_binaryRank_of_prime_sub` adds `hdist : k = 1 ∨ ∀ i, k < n i` (necessary and sufficient for row and column distinctness).
3. **Explicit nonemptiness guards (`0 < m`, `0 < d`, `[Nonempty α]`):**
   Section 2.2.1 (`circulant_block.tex:330`) and the matrix-dimension conventions of the paper assume nonempty block counts ($m \ge 1$) and nonempty matrix dimensions ($n \ge 1$). In Lean, these standing assumptions are written explicitly where required:
   - `hm : 0 < m` in `binaryRank_blockOffDiagOnes_le` and `binaryRank_le_of_diag_memSpecialRectFamily_of_offDiag_eq_one` (Theorem 3.2, `circulant_block.tex:459-464`), `binaryRank_zoComplement_circulantBlockDiag_le` (Theorem 1.2, `circulant_block.tex:234-239, 569-574`), and `exists_weight_comb_iff_exists_int_of_dvd` (Remark 4.5, `circulant_block.tex:795`), ensuring nonempty index sets for $\max_{i \in [m]}$ (`Finset.sup'`) and non-vacuous integer linear combinations.
   - `hd : 0 < d` and `[Nonempty α]` in `exists_fin_submatrix_equiv_circulantBlockDiag_two`, `exists_submatrix_equiv_circulantBlockDiag_two` (Lemma 2.7, `circulant_block.tex:404-406`), and `exists_circulantBlockDiag_two_and_binaryRank` (Theorem 1.4, `circulant_block.tex:253-258`), since a `0 × 0` matrix is vacuously `2`-regular and admits no decomposition with $m \ge 1$ and $n_i \ge 2$.
