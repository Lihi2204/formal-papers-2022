# Formalization of `arXiv:2210.08494v2`: *Brand New K-FACs: Speeding up K-FAC with Online Decomposition Updates*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, algorithms, propositions, and error analysis in:

- **Title**: *Brand New K-FACs: Speeding up K-FAC with Online Decomposition Updates*
- **Author**: Constantin Octavian Puiu
- **Source**: [arXiv:2210.08494v2](https://arxiv.org/abs/2210.08494) (`B_KFAC_arxiv_V2.tex`)

## Source & Attribution

- **Title**: *Brand New K-FACs: Speeding up K-FAC with Online Decomposition Updates*
- **Author(s)**: Constantin Octavian Puiu
- **Copyright**: Copyright © 2022 Constantin Octavian Puiu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.08494 (`arXiv:2210.08494v2`); arXiv cs.LG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: Covers all compiled definitions, matrix factorizations, algorithmic correctness claims, propositions (`Proposition 3.1`, `Proposition 3.2`, `Proposition 4.1`, `Proposition 4.2`), and supporting estimates in Sections 2, 3, 4.1, and 5 of `B_KFAC_arxiv_V2.tex` (`arXiv:2210.08494v2`), together with a formal repair and counterexample for `Algorithm 6` line 474 (see [Formalization Notes](#formalization-notes)). Empirical benchmark runs, GPU timings, CIFAR-10 / `VGG16_bn` measurements, and experimental figures/tables (`Sections 4.2–4.3`, `Section 6`, `Section 7`, `Figures 1–2`, `Tables 1–2`) contain no mathematical theorem statements and are out of scope; the uncompiled `Z_3rd_p_appendix.tex` draft file is excluded.

## Module Architecture

### Paper Formalization (`Papers/arxiv-2210.08494/`)

| Module | Contents |
| :--- | :--- |
| [Papers/arxiv-2210.08494.lean](Papers/arxiv_2210_08494/) | Top-level public export module for `Papers.arxiv_2210_08494`. |
| [Preliminaries.lean](Papers/arxiv_2210_08494/Preliminaries.lean) | Supervised NLL objective, empirical Fisher matrix, NGD step, K-FAC block-diagonal approximation, Kronecker inverse vectorization, EA K-factors, R-KFAC Woodbury inverse (`Algorithm 1`), and spectrum continuation (`Section 3.5`). |
| [Processes.lean](Papers/arxiv_2210_08494/Processes.lean) | Symmetric Brand SVD update (`Algorithm 3`), idealized R-, B-, and overwritten B-processes (`Algorithms 4–5`), `Proposition 3.1`, `Proposition 3.2`, `Section 3.3.1` dominance, and `Section 3.4` (`line 488`) singular-value underestimation. |
| [CorrectionAndApplication.lean](Papers/arxiv_2210_08494/CorrectionAndApplication.lean) | Repaired light correction (`Algorithm 6`, `Footnote 8`), literal square-boundary formula (`literalAlg6Mat`), `Algorithm 7` (`B-KFAC-C`), and linear-time factored inverse application (`Section 5`, `Algorithm 8`). |
| [ErrorAnalysis.lean](Papers/arxiv_2210_08494/ErrorAnalysis.lean) | `Proposition 4.1`, `Proposition 4.2` (universal upper bounds and orthogonal worst-case sequence existence), overall error bound (`eq. 573`), and strict worst-case superiority of B-updates over no updates. |
| [Errata.lean](Papers/arxiv_2210_08494/Errata.lean) | Concrete `Fin 2` Givens counterexample refuting literal `Algorithm 6` (`line 474`) together with square and non-square (`n_crc = 1 < r = 2`) witnesses for the repaired update. |

### Supporting Library Modules (`PaperLib/`)

| Module | Contents |
| :--- | :--- |
| `PaperLib.Analysis.Matrix.MirskyOptimality` | Mirsky's singular-value tail shift and unitarily invariant norm low-rank optimality theorem, symmetric PSD eigen-truncation (`symmPosSemidefTruncSVD`, `projCompress`), Loewner-order monotonicity of singular values and unitarily invariant norms, and four-block orthogonal Frobenius Pythagorean identity. |
| `PaperLib.NumericalAnalysis.LinearAlgebra.BrandSVDUpdate` | Rank-`n` Brand SVD update (`brandUpperFactor`, `brandMiddleMatrix`, `orthComplCols_eq_one_sub_mul`, `exists_orth_compl_thin_qr`, `colAppend_mul_brandUpperFactor`, `brand_compactSVD_update`, `exists_brand_svd_update`), symmetry/PSDness for symmetric updates, and non-degenerate `Fin 4` witnesses (built on `IncrementalSVD`'s `colAppend` and `diagAppend`). |

## Paper-to-Lean Correspondence

| Source Reference (`B_KFAC_arxiv_V2.tex`) | Main Lean Declaration(s) |
| :--- | :--- |
| Eq. `(eqn_optimization_problem)` (L126) | `Papers.arxiv_2210_08494.supervisedNLL`, `supervisedNLL_nonneg`, `supervisedNLL_pos`, `supervisedNLL_const` |
| Eq. `(eqn_FIM)` & NGD step (L134–139) | `Papers.arxiv_2210_08494.fisherMatrix`, `fisherMatrix_posSemidef`, `fisherMatrix_posDef`, `ngdStep`, `fisher_mulVec_ngdStep_eq_neg`, `dotProduct_grad_ngdStep_nonpos` |
| Eq. `(KFAC_matrix_defn)` & Kronecker inverse (L144–147) | `Papers.arxiv_2210_08494.forwardKFactor`, `backwardKFactor`, `kfacMatrix`, `matOfVec`, `kfac_block_inv_mulVec_vec`, `kfacMatrix_isUnit_and_inv`, `kfacMatrix_inv_mulVec_block` |
| Eq. `(eqn_EA_kfac)` (L154) & `(eqn_the_KFAC_process)` (L360) | `Papers.arxiv_2210_08494.eaWeight`, `sum_eaWeight_mul_pow_eq_one`, `eaKFactorClosed`, `eaKFactorRec`, `eaKFactorClosed_eq_eaKFactorRec`, `eaKFactorRec_posSemidef` |
| `Algorithm 1` (`R_KFAC_algorithm`, L191–195) | `Papers.arxiv_2210_08494.dampedLowRank`, `dampedLowRankInv`, `dampedLowRank_isUnit_and_inv`, `rkfac_right_apply_eq`, `rkfac_left_apply_eq`, `rkfac_step_vec_eq` |
| Eq. `(eqn_MS_brand_algo)` & `Algorithm 2` (L217–274) | `Matrix.colAppend`, `Matrix.diagAppend`, `Matrix.orthComplCols_eq_one_sub_mul`, `Matrix.exists_orth_compl_thin_qr`, `Matrix.brandUpperFactor`, `Matrix.colAppend_mul_brandUpperFactor`, `Matrix.brandMiddleMatrix`, `Matrix.brand_add_mul_transpose_eq`, `Matrix.brand_compactSVD_update`, `Matrix.exists_brand_svd_update` |
| `Algorithm 3` (L281–304) | `Matrix.PosSemidef.mul_diagonal_mul_transpose_eq`, `Matrix.symmetric_brandMiddleMatrix_isSymm`, `Matrix.symmetric_brandMiddleMatrix_posSemidef`, `Papers.arxiv_2210_08494.symmBrandMiddleMatrix`, `exists_symm_brand_svd_update`, `symmBrandSVDUpdate` |
| Eq. `(eqn_the_R_process)` (L368) | `Papers.arxiv_2210_08494.rProcess`, `rProcess_posSemidef`, `rank_rProcess_le`, `rProcess_sub_posSemidef` |
| Eq. `(eqn_the_B_process)` & `Algorithm 4` (L331–384) | `Papers.arxiv_2210_08494.bProcessPair`, `bTildeProcess`, `bTruncProcess`, `bTildeProcess_posSemidef`, `bTruncProcess_posSemidef`, `rank_bTruncProcess_le`, `rank_bTildeProcess_le`, `bkfacStep`, `bkfacStep_eq_bTildeProcess` |
| `Proposition 3.1` (L386–392) | `Papers.arxiv_2210_08494.prop_3_1_B_trunc`, `prop_3_1_B_tilde` (via `Matrix.mirsky_symmPosSemidefTruncSVD`) |
| `Proposition 3.2` (`B_overwritten_err`, `B_pure_err`, L410–426) | `Papers.arxiv_2210_08494.bOverwrittenPair`, `bTildeOverwritten`, `bTruncOverwritten`, `prop_3_2_overwritten_err`, `prop_3_2_pure_err`, `prop_3_2_all_posSemidef`, `prop_3_2_one_step_norm_le` |
| `Algorithm 5` (`B-R-KFAC`, L434–451) | `Papers.arxiv_2210_08494.brkfacStep`, `brkfacStep_eq` |
| `Section 3.3.1` (L453–455) | `Papers.arxiv_2210_08494.sec_3_3_1_decomp`, `sec_3_3_1_singularValues_le`, `sec_3_3_1_norm_le` |
| `Algorithm 6` (L462–480), L482 & `Footnote 8` | Repaired: `Papers.arxiv_2210_08494.lightCorrectSub`, `lightCorrectU`, `lightCorrectDiag`, `lightCorrectMat`, `lightCorrectU_isOrthonormalCols`, `lightCorrectMat_eq_add_subspace`, `lightCorrectMat_proj_eq`, `lightCorrectMat_frobenius_sq_eq`, `lightCorrectMat_frobenius_norm_le`, `lightCorrectMat_posSemidef`. Literal counterexample: `literalAlg6Mat`, `alg6_literal_counterexample_fin_two` (see [Formalization Notes](#formalization-notes)). |
| `Section 3.4` (L488 singular-value bound) | `Papers.arxiv_2210_08494.rProcess_singularValues_le`, `bTruncProcess_singularValues_le`, `bTildeProcess_singularValues_le`, `bTildeOverwritten_singularValues_le`, `bTruncOverwritten_singularValues_le` |
| `Algorithm 7` (`B-KFAC-C`, L491–500) | `Papers.arxiv_2210_08494.bkfaccStep`, `bkfaccMat`, `bkfaccStep_isOrthonormalCols`, `bkfaccMat_posSemidef`, `bkfaccMat_frobenius_norm_le` |
| `Section 3.5` Spectrum continuation (L509–513) | `Papers.arxiv_2210_08494.spectrumMin`, `spectrumContinuation_eq`, `spectrumContinuation_posDef`, `spectrumContinuation_mul_cols`, `spectrumContinuation_mulVec_orth`, `spectrumContinuation_sub_posSemidef` |
| `Proposition 4.1` (L525–542) | `Papers.arxiv_2210_08494.noUpdateProcess`, `noUpdateErr`, `prop_4_1_no_update`, `bUpdateErr`, `prop_4_1_b_update` |
| `Proposition 4.2` (L557–568) | `Papers.arxiv_2210_08494.prop_4_2_no_update_le`, `prop_4_2_no_update_eq_of_orth`, `rProcess_zero_ne_zero`, `prop_4_2_exists_worst_case_no_update`, `prop_4_2_exists_worst_case_no_update_Icc`, `prop_4_2_b_update_bound` |
| `Section 4.1` overall bound (L573–575) | `Papers.arxiv_2210_08494.ea_error_norm_triangle_bound`, `b_update_overall_bound`, `no_update_overall_bound`, `b_update_strictly_better_worst_case`, `b_update_err_lt_worst_case_no_update` |
| `Section 5` & `Algorithm 8` (L692–723) | `Papers.arxiv_2210_08494.factoredGrad`, `linearPrecondATranspose`, `linearPrecondG`, `linearPrecondStep`, `linearPrecondATranspose_eq_mul_inv`, `linearPrecondG_eq_inv_mul`, `linearPrecondStep_eq_sandwich`, `linearPrecondStep_vec_eq_kronecker_inv`, `linearPrecondStep_vec_eq_kronecker_inv_of_nonneg` |

## Formalization Notes

### Formalization Errata for `arXiv:2210.08494v2`

This document records statement discrepancies identified between the compiled source TeX
`B_KFAC_arxiv_V2.tex` (`arXiv:2210.08494v2`) and the formalized
theorems under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Algorithm 6, Line 474 (`B_KFAC_arxiv_V2.tex:474`): Missing Subspace Multiplication `Q * U` and Eigenvalue Indexing

- **Source location**: `B_KFAC_arxiv_V2.tex:474` (`Algorithm 6`, line 7; `arXiv:2210.08494v2`).
- **Compiled statement**: With $Q := \tilde{U}^{(l)}_{\cdot,k}[:, \mathrm{col\_idx}] \in \mathbb{R}^{d \times n_{\mathrm{crc}}}$, $\mathcal{M}_{S,k} = Q^{\mathsf{T}} \mathcal{M}_k Q \in \mathbb{R}^{n_{\mathrm{crc}} \times n_{\mathrm{crc}}}$, and symmetric eigendecomposition $U D U^{\mathsf{T}} = \mathrm{symmetric\_EVD}(\mathcal{M}_{S,k})$ ($U, D \in \mathbb{R}^{n_{\mathrm{crc}} \times n_{\mathrm{crc}}}$), line 474 writes:
  $$\tilde{U}^{(l)}_{\cdot,k}[:, \mathrm{col\_idx}] = U; \qquad \tilde{D}^{(l)}_{\cdot,k}[:, \mathrm{col\_idx}] = D.$$
- **Discrepancy**:
  1. **Dimension mismatch in the intended regime $n_{\mathrm{crc}} < r \le d$ (`B_KFAC_arxiv_V2.tex:460`)**: The slice $\tilde{U}^{(l)}_{\cdot,k}[:, \mathrm{col\_idx}]$ has shape $d \times n_{\mathrm{crc}}$ whereas $U$ has shape $n_{\mathrm{crc}} \times n_{\mathrm{crc}}$, and $\tilde{D}^{(l)}_{\cdot,k}[:, \mathrm{col\_idx}]$ has shape $r \times n_{\mathrm{crc}}$ whereas $D$ is an $n_{\mathrm{crc}} \times n_{\mathrm{crc}}$ diagonal eigenvalue matrix intended to overwrite the $n_{\mathrm{crc}}$ selected diagonal entries $\tilde{D}^{(l)}_{\cdot,k}[\mathrm{col\_idx}, \mathrm{col\_idx}]$.
  2. **Square-boundary failure ($d = r = n_{\mathrm{crc}}$)**: Even when $d = r = n_{\mathrm{crc}}$ and $\mathrm{col\_idx}$ selects all columns (so shapes match), assigning $\tilde{U}^{(l)}_{\cdot,k} = U$ instead of $Q U$ omits the change-of-basis factor $Q = \tilde{U}^{(l)}_{\cdot,k}$, causing the reconstructed approximation to evaluate to $U D U^{\mathsf{T}} = \tilde{U}^{\mathsf{T}} \mathcal{M}_k \tilde{U}$ rather than $Q (Q^{\mathsf{T}} \mathcal{M}_k Q) Q^{\mathsf{T}}$. This violates the projection-matching identity $Q^{\mathsf{T}} (\mathcal{M}_k - \tilde{\mathcal{M}}_{\mathrm{new}}) Q = 0$ stated in `B_KFAC_arxiv_V2.tex:482` and can strictly increase the Frobenius error (contrary to Footnote 8).
- **Formal counterexample (`Papers.arxiv_2210_08494.alg6_literal_counterexample_fin_two`)**:
  In `Papers/arxiv-2210.08494/Errata.lean`, taking $d = r = n_{\mathrm{crc}} = 2$, $\mathrm{col\_idx} = \mathrm{id}$, the rational Givens rotation $\tilde{U} = \begin{bmatrix} 3/5 & -4/5 \\ 4/5 & 3/5 \end{bmatrix}$ (`alg6ErratumU`), $\tilde{d} = (5, 0)$ (`alg6ErratumDiag`), and rank-1 PSD target $\mathcal{M}_k = \tilde{U}\,\mathrm{diag}(5, 0)\,\tilde{U}^{\mathsf{T}}$ (`alg6ErratumTarget`) satisfies all input hypotheses with zero pre-correction Frobenius error, yet `literalAlg6Mat` produces $\mathrm{diag}(5, 0)$, satisfies $\tilde{U}^{\mathsf{T}}(\mathcal{M}_k - \tilde{\mathcal{M}}_{\mathrm{new}})\tilde{U} \neq 0$, and strictly increases the Frobenius error from $0$ to $\sqrt{32}$.
- **Repair formalized**:
  Replace line 474 with the subspace-embedded update:
  $$\tilde{U}^{(l)}_{\cdot,k}[:, \mathrm{col\_idx}] \leftarrow Q U, \qquad \tilde{D}^{(l)}_{\cdot,k}[\mathrm{col\_idx}, \mathrm{col\_idx}] \leftarrow D.$$
  This repair is formalized as `lightCorrectU`, `lightCorrectDiag`, and `lightCorrectMat` in `Papers/arxiv-2210.08494/CorrectionAndApplication.lean`, where it is proved to preserve orthonormal columns (`lightCorrectU_isOrthonormalCols`), preserve positive semidefiniteness (`lightCorrectMat_posSemidef`), satisfy $Q^{\mathsf{T}} (\mathcal{M}_k - \tilde{\mathcal{M}}_{\mathrm{corr}}) Q = 0$ (`lightCorrectMat_proj_eq`), and satisfy the exact Footnote 8 Frobenius-error reduction (`lightCorrectMat_frobenius_sq_eq`, `lightCorrectMat_frobenius_norm_le`), with explicit repaired witnesses (`alg6_repaired_fin_two_witness`, `alg6_repaired_nonsquare_witness`) in `Papers/arxiv-2210.08494/Errata.lean`.

### Formalization Notes on Minor Notational Slips

Several minor typographical slips in `B_KFAC_arxiv_V2.tex` are resolved transparently in the formalization without affecting the underlying mathematical claims:
- `Algorithm 3` (`B_KFAC_arxiv_V2.tex:287`): writes $U^{\mathsf{T}} Z$ and $Z_\perp := A - U U^{\mathsf{T}} A$ for $U^{\mathsf{T}} A$ and $A_\perp$ (consistent with lines 289 and 293).
- `Algorithm 4` (`B_KFAC_arxiv_V2.tex:338`): omits the tilde on the left-hand $U^{(l)}_{\Gamma, k-1}$.
- `Proposition 4.1` (`B_KFAC_arxiv_V2.tex:538`): writes $\tilde{\mathcal{M}}_j$ for $\tilde{\mathcal{M}}_i$ in eq. `(err_with_B_update_performed)` (consistent with line 547).
- `Section 5` (`B_KFAC_arxiv_V2.tex:694, 696, 727`): writes $G_k^{(l)} \in \mathbb{R}^{d_{\mathcal{A}}^{(l)} \times n_M^{(l)}}$ where $A_k^{(l)}$ is intended (line 694), and states the B-update applicability inequality with $n_{\mathrm{BS}} + d_M$ instead of $r + n_M < d_M$ (lines 696 and 727; compare line 812). All matrix-algebraic identities in `Section 5` and `Algorithm 8` hold unconditionally for arbitrary dimensions.
