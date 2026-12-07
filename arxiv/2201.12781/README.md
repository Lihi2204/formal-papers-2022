# Low Rank Approximation of Dual Complex Matrices (`arXiv:2201.12781v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Liqun Qi, David M. Alexander, Zhongming Chen, Chen Ling, and Ziyan Luo, *Low Rank Approximation of Dual Complex Matrices* (`arXiv:2201.12781v1`). All declarations live in `namespace Papers.arxiv_2201_12781` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external megatheorems or conjecture axioms.

## Source & Attribution

- **Title**: *Low Rank Approximation of Dual Complex Matrices*
- **Author(s)**: Liqun Qi, David M. Alexander, Zhongming Chen, Chen Ling, Ziyan Luo
- **Copyright**: Copyright © 2022 Liqun Qi, David M. Alexander, Zhongming Chen, Chen Ling, Ziyan Luo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.12781 (`arXiv:2201.12781v1`); arXiv math.NA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Notes

- Every mathematical definition, proposition, theorem, corollary, and algorithm in Sections 2–8.1 and the exact norm/relative-error identities in Example 8.4 of `DCMbrain.tex` (1,614 compiled lines, `arXiv:2201.12781v1`) is formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`DualNumber`, `Matrix`, `EuclideanSpace`, `toEuclideanLin.singularValues`).
- Two minor printed typos in `arXiv:2201.12781v1` (Eq. (50) inside Corollary 6.5 printing `\max` for `\min`, and Algorithm 1 `DCMbrain.tex:1166` printing `-C_{12}^* / (\lambda_1 - \lambda_r)` for `-C_{1r}^* / (\lambda_1 - \lambda_r)`) are documented in [Formalization Notes](#formalization-notes), each accompanied by a concrete counterexample theorem and sharp repaired theorem under standard Lean axioms.
- Section 8.2 numerical tables, rounded floating-point outputs (Examples 8.1–8.3), and the Peppers/Lena image-compression plots and table (Example 8.4, Table 1, Figure 1) are empirical Python experiments and are not replicated as floating-point runs; the exact algebraic Frobenius-norm and relative-error identities stated in Example 8.4 are formally proved in `TruncatedSvdAlgorithms.lean`.

## Module Map

| Module | Paper Coverage | Main Declarations (`Papers.arxiv_2201_12781`) |
| --- | --- | --- |
| [`Papers/arxiv_2201_12781.lean`](Papers/arxiv_2201_12781/) | Umbrella export | Re-exports all eight modules below |
| [`DualComplexNorms.lean`](Papers/arxiv_2201_12781/DualComplexNorms.lean) | Section 2 (Propositions 2.1–2.2) | `IsAppreciable`, `IsInfinitesimal`, `dualSqrt`, `dualAbs`, `dualVecNorm`, `IsUnitDualVec`, `IsOrthonormalDualBasis`, `dualAbs_add_le`, `dualVecNorm_smul`, `dualVecNorm_add_le`, `dualVecNorm_fin_two_witness` |
| [`UnitaryFrobenius.lean`](Papers/arxiv_2201_12781/UnitaryFrobenius.lean) | Section 3 (Propositions 3.1–3.3, 3.6; Corollaries 3.4–3.5; Theorem 3.7) | `IsDualUnitary`, `IsPartiallyDualUnitary`, `extendDualCols`, `IsDualUnitary.mul_conjTranspose_self`, `IsPartiallyDualUnitary.exists_extendDualCols_isDualUnitary`, `exists_isDualUnitary_mul_eq_of_extendDualCols`, `dualFrobNorm`, `IsPartiallyDualUnitary.dualVecNorm_mulVec`, `dualFrobNorm_unitary_mul_mul_unitary` |
| [`HermitianEigenvalues.lean`](Papers/arxiv_2201_12781/HermitianEigenvalues.lean) | Section 4 (Theorems 4.1–4.2, 4.4–4.5; Proposition 4.3) | `IsDualEigenpair`, `IsDualEigenvalue`, `dualQuadForm`, `IsDualPosSemidef`, `IsDualPosDef`, `dualEigenvalues`, `exists_unitary_conjTranspose_mul_mul_eq_diagonal`, `exists_grouped_dualEigenvalues`, `grouped_dualEigenvalues_unique`, `isDualEigenvalue_iff`, `isDualPosSemidef_iff_dualEigenvalues_nonneg`, `isDualPosDef_iff_dualEigenvalues_pos_appreciable` |
| [`SingularValueDecomposition.lean`](Papers/arxiv_2201_12781/SingularValueDecomposition.lean) | Section 5 (Theorems 5.1–5.2) | `exists_grouped_dualEigenvalues_conjTranspose_mul_self`, `dualSingularValues`, `exists_dualSVD_rectDiagonal`, `exists_dualSVD`, `dualSVD_unique`, `eq_sum_vecMulVec_of_unitary_rectDiagonal`, `exists_fin_three_two_dualSVD_witness` |
| [`DualRanks.lean`](Papers/arxiv_2201_12781/DualRanks.lean) | Section 6 (Propositions 6.1–6.3; Theorems 6.4, 6.8; Corollaries 6.5–6.7) | `dualRank`, `dualARank`, `dualRank_unitary_mul_mul_unitary`, `dualRank_eq_conjTranspose_transpose_map_star`, `dualRank_mul_le_min`, `dualARank_mul_le_min`, `setOf_exists_mul_eq_Ici_dualRank`, `dualRank_eq_sInf_factorization`, `not_isGreatest_dualRank_factorization_witness`, `dualRank_stackDualRows_le`, `dualRank_add_bounds_int`, `fst_dualSingularValues_eq_singularValues_map_fst`, `dualARank_eq_rank_map_fst` |
| [`EckartYoung.lean`](Papers/arxiv_2201_12781/EckartYoung.lean) | Section 7 (Theorem 7.1) & Section 8.1 (Eqs. (60)–(62)) | `dualFrobNorm_eq_dualVecNorm_dualSingularValues`, `isGreatest_dualVecNorm_mulVec_unit`, `isGreatest_dualVecNorm_mulVec_unit_orth`, `dualSingularValues_le_sub_of_dualRank_le`, `dualSvdTruncSub`, `dualSvdTrunc`, `dualFrobNorm_sub_dualSvdTruncSub_le_of_dualRank_le`, `eckartYoung_sum_vecMulVec`, `dualSvdTruncFinset`, `eckartYoung_nonunique_of_singularValue_tie` |
| [`GramUnitaryAlgorithm.lean`](Papers/arxiv_2201_12781/GramUnitaryAlgorithm.lean) | Section 8.1 (Algorithm 1 & line 1166 correction) | `alg1DiagBlock`, `alg1BlockDiag`, `alg1SkewPerturb`, `alg1Unitary`, `alg1Eigenvalues`, `isDualUnitary_alg1Unitary`, `alg1_correct`, `alg1_gram_zero_block`, `exists_alg1_decomposition`, `alg1PrintedSkewPerturb3`, `alg1_printed_line1166_counterexample` |
| [`TruncatedSvdAlgorithms.lean`](Papers/arxiv_2201_12781/TruncatedSvdAlgorithms.lean) | Section 8.1 (Algorithm 2) & Section 8.2 (Example 8.4 norm identities) | `alg2V1`, `alg2G`, `alg2U`, `alg2V`, `alg2SingularValues`, `alg2Sigma`, `isPartiallyDualUnitary_alg2V1`, `alg2_svd_eq`, `alg2_singularValues_eq`, `alg2_truncated_svd_optimal`, `exists_alg2_execution`, `dualFrobNorm_eq_dualSqrt_sum_sq_of_map_fst_ne_zero`, `dualFrobNorm_trunc_sub_eq_dualSqrt_sum_sq_of_lt_dualARank`, `dualTruncRelErr_nonneg`, `dualTruncRelErr_le_one`, `dualTruncRelErr_eq_zero_iff`, `dualTruncRelErr_antitone`, `dualTruncRelErr_le_of_dualRank_le`, `exists_fin_three_sec8_benchmark_witness` |

## Formalization Notes

This section records discrepancies identified in the compiled LaTeX source (`DCMbrain.tex`, `arXiv:2201.12781v1`) during formalization. Each entry is accompanied by a concrete counterexample theorem and a sharp repaired theorem proved under standard Lean axioms in `namespace Papers.arxiv_2201_12781`.

### 1. Section 6, Corollary 6.5 and its enclosed Eq. (50) (`DCMbrain.tex:852–860`, `arXiv:2201.12781v1`)

- **Compiled statement**: Eq. (50) inside Corollary 6.5 prints
  $$\mathrm{Rank}(A) = \max \{ r : A = BC,\ B \in \mathbb{DC}^{m \times r},\ C \in \mathbb{DC}^{r \times n} \}.$$
- **Discrepancy**: The accompanying proof (`DCMbrain.tex:858–860`) shows $\mathrm{Rank}(A) \le r$ for every factorization $A = BC$ through inner dimension $r$ and achieves equality at $r = \mathrm{Rank}(A)$ via the dual SVD, identifying $\mathrm{Rank}(A)$ as the *minimum* (`\min`) rather than the maximum (`\max`). Padding $B$ with zero columns and $C$ with zero rows realizes every $r \ge \mathrm{Rank}(A)$, so the unconstrained factorization set is $\{r \in \mathbb{N} : r \ge \mathrm{Rank}(A)\}$ and has no greatest element; if restricted to $r \le \min\{m, n\}$, its greatest element is $\min\{m, n\}$, which differs from $\mathrm{Rank}(A)$ whenever $\mathrm{Rank}(A) < \min\{m, n\}$.
- **Counterexample**: `Papers.arxiv_2201_12781.not_isGreatest_dualRank_factorization_witness` in `Papers/arxiv_2201_12781/DualRanks.lean` exhibits $A = \mathrm{diag}(1, 0) \in \mathbb{DC}^{2 \times 2}$ with $A \ne 0$ and $\mathrm{Rank}(A) = 1$, proving that its unconstrained factorization set has no greatest element and its $\{r \le \min(2,2)\}$-bounded factorization set has greatest element $2 \ne 1$.
- **Repair**: `Papers.arxiv_2201_12781.setOf_exists_mul_eq_Ici_dualRank`, `Papers.arxiv_2201_12781.isLeast_dualRank_factorization`, and `Papers.arxiv_2201_12781.dualRank_eq_sInf_factorization` in `Papers/arxiv_2201_12781/DualRanks.lean` prove that the factorization set equals `Set.Ici (dualRank A)` and that `dualRank A` is its least element (`sInf`).

### 2. Section 8.1, Algorithm 1 (`DCMbrain.tex:1166`, `arXiv:2201.12781v1`)

- **Compiled statement**: In the display defining the skew-Hermitian block matrix $P_{\mathcal{I}}$ (`DCMbrain.tex:1161–1168`), the bottom-left $(r, 1)$ block on line 1166 is printed as
  $$-\frac{C_{12}^*}{\lambda_1 - \lambda_r}.$$
- **Discrepancy**: For $P_{\mathcal{I}}$ to be skew-Hermitian ($P_{\mathcal{I}}^* = -P_{\mathcal{I}}$) and to cancel the off-diagonal $(1, r)$ and $(r, 1)$ blocks of $M = S^* B_{\mathcal{I}} S$, the $(r, 1)$ block must be $-C_{1r}^* / (\lambda_1 - \lambda_r)$ matching the top-right $(1, r)$ block $C_{1r} / (\lambda_1 - \lambda_r)$. Whenever $r \ge 3$ and $C_{12} \ne C_{1r}$, the printed matrix fails to be skew-Hermitian, the constructed matrix $U_B = S \hat{V}_B + S P_{\mathcal{I}}^* \hat{V}_B \epsilon$ fails to be dual unitary, and $U_B \Sigma_B U_B^* \ne B$.
- **Counterexample**: `Papers.arxiv_2201_12781.alg1_printed_line1166_counterexample` in `Papers/arxiv_2201_12781/GramUnitaryAlgorithm.lean` constructs an explicit Gram matrix $B = A^* A \in \mathbb{DC}^{3 \times 3}$ with standard eigenvalues $(9, 4, 1)$ and $C_{12} = 3 \ne 0 = C_{13}$, proving that the printed `alg1PrintedSkewPerturb3` is not skew-Hermitian, its `U_printed` is not dual unitary, and `U_printed * Σ_B * U_printedᴴ ≠ B`, while the repaired matrix satisfies both `IsDualUnitary` and `B = U_repaired * Σ_B * U_repairedᴴ`.
- **Repair**: `Papers.arxiv_2201_12781.alg1SkewPerturb`, `Papers.arxiv_2201_12781.alg1SkewPerturb_conjTranspose`, `Papers.arxiv_2201_12781.isDualUnitary_alg1Unitary`, and `Papers.arxiv_2201_12781.alg1_correct` in `Papers/arxiv_2201_12781/GramUnitaryAlgorithm.lean` formalize the repaired Algorithm 1 for arbitrary Hermitian dual complex matrices and prove exact unitarity and spectral reconstruction, which feed directly into Algorithm 2 in `Papers/arxiv_2201_12781/TruncatedSvdAlgorithms.lean`.
