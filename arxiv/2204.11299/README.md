# Formalization of `arXiv:2204.11299v1`: *Extensions of the Schur majorisation inequalities*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Source paper**: Rajendra Bhatia and Rajesh Sharma, *Extensions of the Schur majorisation inequalities*, Linear Algebra and its Applications (2022), `arXiv:2204.11299v1` (`main.tex`).
- **Lean version**: `v4.36.0` (`module` system).
- **Umbrella target**: `Papers.arxiv_2204_11299` ([`Papers/arxiv_2204_11299.lean`](Papers/arxiv_2204_11299/)).

## Source & Attribution

- **Title**: *Extensions of the Schur majorisation inequalities*
- **Author(s)**: Rajendra Bhatia, Rajesh Sharma
- **Copyright**: Copyright © 2022 Rajendra Bhatia, Rajesh Sharma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.11299 (`arXiv:2204.11299v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

- **Index-range repair in `(1.9)` (`Theorem 2`, `main.tex:95-100`, `arXiv:2204.11299v1`) and `(2.9)` (`main.tex:149-154`, `arXiv:2204.11299v1`)**:
  Both equations print the inner off-diagonal modulus sum in the denominator as $\sum_{s=1,\, s \ne i}^{r+1} |a_{is}|$ rather than summing over `{1, ..., r, t} \ {i}` (the off-diagonal indices of the `(r + 1) × (r + 1)` principal submatrix `P` supported on diagonal entries `a₁₁, ..., a_{rr}, a_{tt}`).
  - When `t = r + 1` (0-based `t.1 = r`), the two index sets coincide and the printed inequality holds literally (`Papers.arxiv_2204_11299.sum_eigenvaluesInc_prefix_le_sub_offDiagSqSum_div_of_val_eq`).
  - When `t > r + 1` (0-based `r < t.1`), the literal printed formula does not hold in general under the standing hypotheses: on the `3 × 3` symmetric (hence Hermitian) non-diagonal matrix `A = ![![0, 0, 3], ![0, 0, 0], ![3, 0, 8]]` with monotone diagonals `0 ≤ 0 ≤ 8` and `r = 1`, `t = 3` (0-based `t = 2`), the literal denominator evaluates to `8 - 0 = 8 > 0`, giving RHS `-9/8`, whereas `λ₁(A) = λ₁(P) = -1 > -9/8`. Compiling standard-Lean-axioms disproofs are provided in `Papers.arxiv_2204_11299.th2_literal_eq1_9_disproof` and `Papers.arxiv_2204_11299.eq2_9_literal_disproof`.
  - Summing instead over `principalPrefixIndexSet r t \ {i}` (`{0, ..., r - 1, t} \ {i}` in 0-based indexing) gives the sharp repaired forms `Papers.arxiv_2204_11299.submatrix_sum_eigenvaluesInc_prefix_le_sub_div` for `(2.9)` and `Papers.arxiv_2204_11299.sum_eigenvaluesInc_prefix_le_sub_offDiagSqSum_div` / `Papers.arxiv_2204_11299.sum_eigenvaluesInc_prefix_le_sub_offDiagSqSum_div_of_nondiag` for Theorem 2 / `(1.9)` (including zero-denominator coverage via `Papers.arxiv_2204_11299.sum_norm_sq_eq_zero_of_principalPrefix_denom_eq_zero`). Downstream applications in the paper (`Example 1`, `r = 2`, `t = 3`) satisfy `t = r + 1`, where both forms coincide.
- **Minor subscript notation note in `(2.8)` (`main.tex:147`, `arXiv:2204.11299v1`)**:
  Equation `(2.8)` prints `\min_i (a_{ii} - r)` without subscript `i` on `r_i`; surrounding text (`(1.8)` and line 139) and `(2.9)` confirm `r_i` (`Matrix.offDiagRowSum i`), as formalized in `Papers.arxiv_2204_11299.sum_eigenvaluesInc_init_le_sum_diag_sub_div` and `Papers.arxiv_2204_11299.sum_eigenvaluesInc_init_le_sum_diag_sub_div_of_nondiag`.

## Architecture

### Reusable Matrix Foundations (`PaperLib/`)
1. [`PaperLib.Analysis.Matrix.Interlacing`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Matrix/Interlacing.lean) — Ascending eigenvalues `Matrix.IsHermitian.eigenvaluesInc`, `Interlaces`, `TightlyInterlaces`, `StepInterlaces`, Cauchy submatrix interlacing (`Interlaces.submatrix`), and Poincaré separation (`Interlaces.conjTranspose_mul_mul`).
2. [`PaperLib.Analysis.Matrix.BhatiaDavis`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Matrix/BhatiaDavis.lean) — Off-diagonal squared sums `Matrix.offDiagSqSum`, Spectral–Loewner interval characterizations, matrix & scalar Bhatia–Davis variance inequalities (`PositiveLinearMap.bhatiaDavis_sq_sub_apply_sq_le`, `PositiveLinearMap.bhatiaDavis_re_state`), coordinate functional `PositiveLinearMap.diagFunctional`, signed Hermitian Gershgorin extreme bounds, trace identities, and subset/prefix Schur majorization (`Matrix.IsHermitian.sum_eigenvaluesInc_prefix_le_sum_diag`).

### Paper Formalization (`Papers/arxiv_2204_11299/`)
1. [`Papers/arxiv_2204_11299/Defs.lean`](Papers/arxiv_2204_11299/Defs.lean) — 1-to-1 recalls of `(1.1)`, `(1.5)`–`(1.6)`, `(2.1)`–`(2.3)`, and `(2.5)`, direct Schur endpoints `(1.3)`, prefix majorization and trace equality `(1.4)`, permutation-similarity invariance and diagonal-ordering existence (`exists_perm_monotone_re_diag`), trace-complement identity `(2.7)`, and principal submatrix prefix embeddings (`principalPrefixInsertEmbed`, `principalPrefixIndexSet`).
2. [`Papers/arxiv_2204_11299/ExtremeEigenvalues.lean`](Papers/arxiv_2204_11299/ExtremeEigenvalues.lean) — Positive unital linear functional variance nonnegativity, Bhatia–Davis functional eigenvalue bounds `(2.4)` and `(2.6)` (with duals), scalar-matrix rigidity for both extremal eigenvalues, Theorem 1 (`(1.7)` and `(1.8)`), unguarded coordinate bounds, and trace-complement `(n - 1)`-prefix bound `(2.8)`.
3. [`Papers/arxiv_2204_11299/InterlacingBounds.lean`](Papers/arxiv_2204_11299/InterlacingBounds.lean) — Principal `2 × 2` submatrix embedding (`principalTwoByTwoEmbed`) and closed-form eigenvalues (`principalTwoByTwo_eigenvalues`), Cauchy interlacing bounds `(2.10)`–`(2.12)`, and Theorem 3 (`(1.10)`).
4. [`Papers/arxiv_2204_11299/SchurExtensions.lean`](Papers/arxiv_2204_11299/SchurExtensions.lean) — Denominator nonnegativity, strict positivity, and zero-denominator numerator-vanishing guards on `principalPrefixIndexSet r t`, repaired `(2.9)` and Theorem 2 (`(1.9)`) in both unguarded and standing-hypothesis forms, and exact literal agreement when `t = r + 1`.
5. [`Papers/arxiv_2204_11299/ErrataAndExamples.lean`](Papers/arxiv_2204_11299/ErrataAndExamples.lean) — Compiling disproofs of the literal `(1.9)` and `(2.9)` index range for `t > r + 1` under all standing hypotheses, Example 1 mutual independence, and the joint non-real complex witness `bhatiaSharma_joint_complex_witness`.

## Source Mapping (`main.tex`)

All declarations below reside in `namespace Papers.arxiv_2204_11299`.

| Paper Item | Location | Lean Declaration(s) |
| :--- | :--- | :--- |
| `(1.1)` Monotone eigenvalues | `main.tex:58` | `eigenvaluesInc_mono` |
| `(1.2)` Monotone diagonals | `main.tex:62` | Explicit `Monotone (fun i ↦ RCLike.re (A i i))` binder |
| `(1.3)` Schur endpoints | `main.tex:66` | `eigenvaluesInc_zero_le_re_diag_and_re_diag_le_last` |
| `(1.4)` Schur majorization | `main.tex:70` | `schur_majorization_prefix_le_and_trace_eq` |
| `(1.5)`–`(1.6)` Row/sq sums | `main.tex:77–81` | `offDiagRowSum_eq`, `offDiagSqSum_eq` |
| Permutation similarity | `main.tex:83` | `perm_similarity_invariants`, `exists_perm_monotone_re_diag`, `exists_perm_hermitian_monotone_diag_nondiag` |
| Theorem 1 / `(1.7)`–`(1.8)` | `main.tex:85–93` | `schur_minEigenvalue_le`, `schur_le_maxEigenvalue`, `schur_extreme_eigenvalues` |
| Theorem 2 / `(1.9)` (repaired) | `main.tex:96–100` | `sum_eigenvaluesInc_prefix_le_sub_offDiagSqSum_div`, `sum_eigenvaluesInc_prefix_le_sub_offDiagSqSum_div_of_nondiag`, `sum_eigenvaluesInc_prefix_le_sub_offDiagSqSum_div_of_val_eq` (+ `th2_literal_eq1_9_disproof`) |
| Theorem 3 / `(1.10)` | `main.tex:102–106` | `sum_eigenvaluesInc_prefix_le_sub_half_sqrt_diff` |
| `(2.1)` Matrix Bhatia–Davis | `main.tex:114` | `bhatiaDavis_matrix_ineq` |
| `(2.2)` Cauchy interlacing | `main.tex:118` | `cauchy_interlacing_submatrix` |
| `(2.3)` Scalar Bhatia–Davis | `main.tex:125` | `bhatiaDavis_scalar_ineq` |
| `(2.4)` & dual | `main.tex:129, 139` | `minEigenvalue_le_re_apply_sub_div`, `re_apply_add_div_le_maxEigenvalue` |
| `(2.5)` Gershgorin & dual | `main.tex:133, 139` | `gershgorin_maxEigenvalue_le`, `gershgorin_le_minEigenvalue` |
| `(2.6)` & scalar rigidity | `main.tex:137–139` | `minEigenvalue_le_re_apply_sub_div_sup'_offDiagRowSum`, `re_apply_add_div_inf'_offDiagRowSum_le_maxEigenvalue`, `eq_smul_one_of_maxEigenvalue_eq_diag_zero`, `eq_smul_one_of_diag_last_eq_minEigenvalue` |
| `(2.7)` Trace complement | `main.tex:143` | `maxEigenvalue_eq_re_trace_sub_sum_eigenvaluesInc_init` |
| `(2.8)` `(n - 1)`-prefix | `main.tex:147` | `sum_eigenvaluesInc_init_le_sum_diag_sub_div`, `sum_eigenvaluesInc_init_le_sum_diag_sub_div_of_nondiag` |
| `(2.9)` Submatrix bound (repaired) | `main.tex:152` | `submatrix_sum_eigenvaluesInc_prefix_le_sub_div` (+ `eq2_9_literal_disproof`) |
| `2 × 2` eigenvalues | `main.tex:161` | `principalTwoByTwo_eigenvalues` |
| `(2.10)` `2 × 2` max bound | `main.tex:163` | `diag_last_add_half_sqrt_diff_le_maxEigenvalue`, `diag_add_half_sqrt_diff_le_maxEigenvalue` |
| `(2.11)` `2 × 2` `(n - 1)`-prefix | `main.tex:168` | `sum_eigenvaluesInc_init_le_sum_diag_sub_half_sqrt_diff` |
| `(2.12)` `2 × 2` submatrix prefix | `main.tex:173` | `submatrix_sum_eigenvaluesInc_prefix_le_sub_half_sqrt_diff` |
| `Example 1` independence | `main.tex:178–197` | `bhatiaSharma_example1_independence` |
| Complex joint witness | — | `bhatiaSharma_joint_complex_witness` |
