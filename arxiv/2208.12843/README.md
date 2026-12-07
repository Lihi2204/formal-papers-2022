# Formalization of *A Breakdown Free Numerical Algorithm for Inverting General Tridiagonal Matrices* (`arXiv:2208.12843v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A Breakdown Free Numerical Algorithm for Inverting General Tridiagonal Matrices*
- **Author(s)**: Moawwad El-Mikkawy, Abdelrahman Karawia
- **Copyright**: Copyright © 2022 Moawwad El-Mikkawy, Abdelrahman Karawia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.12843 (`arXiv:2208.12843v1`); arXiv math.NA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of `arXiv:2208.12843v1` (`mybibfile.tex`, lines 1–456) verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no extra axioms.

All declarations are isolated inside `namespace Papers.arxiv_2208_12843` and formulated over canonical `Matrix (Fin n) (Fin n) R` carriers (`Matrix.tridiagonalMatrix`, `Matrix.IsTridiagonal`, `Matrix.reversal`, `Matrix.IsCentrosymmetric`, `Matrix.hadamard`, and `Matrix.PosDef`).

### Modules

1. [`Papers/arxiv-2208.12843.lean`](Papers/arxiv_2208_12843/): Top-level module re-exporting all three formalization components.
2. [`Papers/arxiv-2208.12843/DeterminantAlgorithms.lean`](Papers/arxiv_2208_12843/DeterminantAlgorithms.lean):
   - **Section 1**: General tridiagonal matrices `tridMat b d a n`, equivalence between `Matrix.IsTridiagonal` and off-band (`|i - j| > 1`) vanishing (`isTridiagonal_iff_natAbs_sub_gt_one`), existence of sequence parameters (`isTridiagonal_iff_exists_tridMat`), and negated off-diagonal sequences `negSuperdiag` (`p_i = -a_i`) and `negSubdiag` (`q_i = -b_i`).
   - **Section 2**: Reversal matrix `reversal` (`det_reversal_eq_one_or_neg_one`, `reversal_transpose_and_inv`), matrix rotation `matrixRotate` (`isCentrosymmetric_iff_eq_matrixRotate`, `det_matrixRotate`, `matrixRotate_tridMat`), forward/backward diagonal pivots `forwardPivot` (`c_i`) and `backwardPivot` (`e_i`), leading/trailing principal minors `leadingMinor` (`f_i`) and `trailingMinor` (`g_i`), three-term recurrences (`leadingMinor_add_two`, `trailingMinor_rec`), guarded pivot-product identities (`leadingMinor_eq_prod_forwardPivot`, `trailingMinor_eq_prod_backwardPivot`), nonsingularity pivot criteria with the rational counterexamples `section2MatA` and `section2MatB`, positive-definiteness characterizations for symmetric tridiagonal matrices over linearly ordered fields (`posDef_tridMat_symm_iff_forwardPivot_pos`, `posDef_tridMat_symm_iff_backwardPivot_pos`), and the breakdown-free determinant algorithms `DETGTRIF` (`detgtriF`, `detgtriF_eq_det`) and `DETGTRIG` (`detgtriG`, `detgtriG_eq_det`).
3. [`Papers/arxiv-2208.12843/MainInversion.lean`](Papers/arxiv_2208_12843/MainInversion.lean):
   - **Section 3**:
     - **Lemma 1**: `lemma1_minor_identity` (`f_k g_{k+1} - d_k f_{k-1} g_{k+1} + f_{k-1} g_k = f_n` over any commutative ring), `lemma1_pivot_identity` (`(c_k - d_k + e_k) f_{k-1} g_{k+1} = f_n` under guarded pivot nonvanishing), and the breakdown witness `lemma1_pivot_identity_breakdown_counterexample` on `section2MatA`.
     - **Theorem 2**: `tridInvFormula` and `tridMat_inv_eq_tridInvFormula`, proving unconditionally over any field `K` that whenever `(tridMat b d a n).det ≠ 0`, `(tridMat b d a n)⁻¹ = tridInvFormula b d a n` without assuming nonvanishing pivots.
     - **Theorem 1 (Huang–McColl)**: `tridMat_inv_eq_huang_prod` and `tridMat_inv_eq_huang_rec` under nonzero forward and backward pivots, together with the totalization-free breakdown witness `theorem1_huang_breakdown_counterexample` on `section2MatA`.
     - **Eq. (19) & Algorithm 3 (`HINVGTRI`)**: `tridInvKroneckerSum_eq_tridInvFormula`, `hinvgtri`, `hinvgtri_eq_none_iff_det_eq_zero`, `hinvgtri_eq_some_inv`, and `hinvgtriMatrix_eq_inv`.
     - **Remarks 1–4**: Zero-block corollaries (`tridInvFormula_eq_zero_of_superdiag_eq_zero`, `tridInvFormula_eq_zero_of_subdiag_eq_zero`, `tridInvFormula_eq_zero_of_leadingMinor_eq_zero`, `tridInvFormula_eq_zero_of_trailingMinor_eq_zero`), symmetric Hadamard product factorization `tridMat_inv_eq_hadamard_symm` (`B_n = R^{sym} ⊙ S`), and centrosymmetric minor duality `centrosymmetric_trailingMinor_rev_eq_leadingMinor`.
4. [`Papers/arxiv-2208.12843/Examples.lean`](Papers/arxiv_2208_12843/Examples.lean):
   - **Section 4**: Formalizations of Examples 1–5 (`example1_singular`, `example2_fonseca_pivots_minors_and_inverse` for general `n ≥ 2` including all pivots, minors, determinant, and inverse, `example3_minors_and_inverse`, `example4_centrosymmetric_and_inverse` for general `n`, and `example5_minors_and_inverse`), plus witnesses for the printed typographical discrepancies in Examples 3 and 5 (`example3_d4_typo_witness`, `example5_printed_matrix_typo_witness`).

## Formalization Notes

See [Formalization Notes](#formalization-notes) for concise mathematical notes on implicit nonvanishing hypotheses and minor typographical discrepancies in `arXiv:2208.12843v1`, together with their compiling Lean witnesses.

All line numbers and labels below refer to the compiled LaTeX source `mybibfile.tex` of `arXiv:2208.12843v1`.

1. **Implicit nonvanishing pivot hypotheses in Eqs. (7)–(8), Eq. (15), and Theorem 1 (`mybibfile.tex`, lines 146–152, 259, 268–288)**:
   - *Source statement*: Equations (7) and (8) write $f_i = \prod_{r=1}^i c_r = c_i f_{i-1}$ and $g_i = \prod_{r=i}^n e_r = e_i g_{i+1}$, Lemma 1 Eq. (15) writes $(c_i - d_i + e_i) f_{i-1} g_{i+1} = f_n$, and Theorem 1 (citing Huang & McColl 1997) expresses $A_n^{-1}$ via $1/(c_i - d_i + e_i)$, $y_i = a_i / c_i$, and $v_i = b_i / e_{i+1}$ under the sole hypothesis that $A_n$ is nonsingular.
   - *Formalization note*: When an intermediate pivot vanishes ($c_r = 0$ or $e_r = 0$), subsequent pivots involve division by zero and Eqs. (7), (8), (15), (16), and (17) break down even though $\det(A_n) \ne 0$ (as noted in the paper's motivation in Section 1, line 86, and illustrated by the $3 \times 3$ matrices $A$ and $B$ on lines 176–189). In the formalization, explicit nonvanishing guards on the preceding forward pivots (`c_r ≠ 0`) and succeeding backward pivots (`e_r ≠ 0`) are included in `leadingMinor_eq_prod_forwardPivot`, `trailingMinor_eq_prod_backwardPivot`, `lemma1_pivot_identity`, `tridMat_inv_eq_huang_prod`, and `tridMat_inv_eq_huang_rec`, while `section2MatA_pivot_prod_ne_det`, `section2MatB_pivot_prod_ne_det`, `lemma1_pivot_identity_breakdown_counterexample`, and `theorem1_huang_breakdown_counterexample` exhibit totalization-free breakdowns of Eqs. (7), (8), (15), and (16) for every scalar value assigned to the undefined quotients.

2. **Pairwise shorthand `$c_2 = e_2 = 0$` for the two $3 \times 3$ matrices $A$ and $B$ (`mybibfile.tex`, line 189)**:
   - *Source statement*: Line 189 writes "$\det(A) = -4 \ne 0$ and $\det(B) = 2 \ne 0$ although $c_2 = e_2 = 0$."
   - *Formalization note*: Individually, $A$ has $c_2 = 0$ and $e_2 = -1/3$, whereas $B$ has $e_2 = 0$ and $c_2 = 5/3$. Both witnesses are verified in `section2MatA_counterexample` and `section2MatB_counterexample` (`DeterminantAlgorithms.lean`).

3. **Symmetry of the Hadamard factor $R$ in Remark 3, Eq. (21) (`mybibfile.tex`, lines 340–345)**:
   - *Source statement*: Equation (21) defines $r_{ij} = r_{ji} = f_{i-1} g_{j+1} / \Delta$ for all $i \ne j$ and states $B_n = R \circ S$.
   - *Formalization note*: For general (non-centrosymmetric) tridiagonal matrices, $f_{i-1} g_{j+1} / \Delta \ne f_{j-1} g_{i+1} / \Delta$, so the unsymmetrized matrix `tridInvHadamardRawR` is not symmetric and fails $(R \circ S)_{ij} = (A_n^{-1})_{ij}$ for $i > j$ (`remark3_raw_hadamard_asymmetry_counterexample` on Example 3). Symmetrizing $r_{ij} = f_{\min(i,j)-1} g_{\max(i,j)+1} / \Delta$ (`tridInvHadamardR`) satisfies both $r_{ij} = r_{ji}$ (`isSymm_tridInvHadamardR`) and $B_n = R \circ S$ (`tridMat_inv_eq_hadamard_symm`).

4. **Domain bound $n \ge 2$ in Example 2 (`mybibfile.tex`, lines 379–396)**:
   - *Source statement*: Example 2 considers the $n \times n$ Fonseca matrix with $d_1 = -1$, $d_2 = \dots = d_{n-1} = -2$, and $d_n = -(n-1)/n$, stating $\det(A_n) = (-1)^{n-1}/n$ and $A_n^{-1} = [\max(i, j)]_{1 \le i,j \le n}$.
   - *Formalization note*: For $n = 1$, $-(n-1)/n = 0$ yields the singular $1 \times 1$ zero matrix (whereas $d_1 = -1$ gives $A_1 = [-1]$ with $A_1^{-1} = [-1]$). Theorem `example2_fonseca_pivots_minors_and_inverse` (`Examples.lean`) states the explicit hypothesis `2 ≤ n`, under which all pivot, minor, determinant, and inverse formulas hold unconditionally over any field of characteristic zero.

5. **Minor typographical entries in Examples 3 and 5 (`mybibfile.tex`, lines 406 and 450–451)**:
   - *Source statement*: Example 3 (line 406) prints $d = [25, 13, 5, -1]^t$ while the displayed matrix (line 402) has $(4, 4)$-entry $1$; Example 5 (lines 450–451) prints $-1$, $+1$, and $-1$ in the $(4, 4)$, $(5, 3)$, and $(5, 4)$ entries of $A^{-1}$ whereas $A_5$ is symmetric and its exact inverse has $-1/2$, $-1$, and $-1/2$ in those positions.
   - *Formalization note*: Theorems `example3_minors_and_inverse` and `example5_minors_and_inverse` (`Examples.lean`) formalize the consistent matrices and exact inverses, while `example3_d4_typo_witness` ($\det = -1064 \ne 576$ when $d_4 = -1$) and `example5_printed_matrix_typo_witness` ($(A_5 \cdot M_{\mathrm{printed}})_{4, 3} = -2 \ne 0$) record the exact discrepancies.
