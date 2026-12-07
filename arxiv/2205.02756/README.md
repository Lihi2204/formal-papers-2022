# Eigenvalues and Diagonal Elements (`arXiv:2205.02756`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Rajendra Bhatia and Rajesh Sharma, *Eigenvalues and Diagonal Elements* (`arXiv:2205.02756`, `2022-04-03`).

## Source & Attribution

- **Title**: Eigenvalues and Diagonal Elements
- **Authors**: Rajendra Bhatia, Rajesh Sharma
- **Source**: [arXiv:2205.02756v1](https://arxiv.org/abs/2205.02756) (`arXiv:2205.02756`, `2022-04-03`, `arXiv math.CO`)
- **Copyright**: Copyright © 2022 Rajendra Bhatia and Rajesh Sharma (retained under the Creative Commons Attribution 4.0 International license)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original work and this adaptation are provided as-is without warranties of any kind (see Section 5 of CC BY 4.0 at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules and `README.md` are an AI-generated Lean 4 formalization adapted from the source preprint `arXiv:2205.02756`. Mathematical definitions, statements, and proofs have been translated into Lean 4. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, inequalities `(1)`–`(10)`, Theorems 1 and 2, auxiliary lemmas, remarks (including the $\det M_3 \ge 0$ generalization and an explicit matrix outside $\mathcal{P} \cup \mathcal{I}$, negation invariance of $\mathcal{I}$ vs. non-invariance of $\mathcal{P}$, and the graph signless Laplacian and real-symmetric specializations), and both counterexamples from `arXiv:2205.02756` (`2022-04-03`).

## Formalization Notes

None.

## Mathematical Summary & Section-to-Module Mapping

All paper-specific declarations live inside `namespace Papers.arxiv_2205_02756`:

| Source reference | Content | Lean module & main declarations |
| :--- | :--- | :--- |
| Standing notation | Ascending eigenvalues $\lambda_1 \le \dots \le \lambda_n$ and diagonals $a_1 \le \dots \le a_n$ | `Defs.lean` & `Majorization.lean`: `Matrix.IsHermitian.eigenvaluesInc`, `sortedDiag`, `sortedDiag_fin_eq_incSort`, `sortedDiag_mono`, `sortedDiag_neg` |
| Equation `(1)` | Extremal bounds $\lambda_1 \le a_1$ and $\lambda_n \ge a_n$ | `Majorization.lean`: `eigenvaluesInc_zero_le_sortedDiag_zero`, `sortedDiag_last_le_eigenvaluesInc_last` |
| Equation `(2)` | Schur majorization $\sum_{j=1}^k \lambda_j \le \sum_{j=1}^k a_j$ and Schur–Horn converse | `Majorization.lean`: `sum_eigenvaluesInc_le_sum_sortedDiag`, `prefixSum_eigenvaluesInc_le_prefixSum_sortedDiag`, `re_diag_majorizedBy_eigenvaluesInc`, `sortedDiag_majorizedBy_eigenvaluesInc`, `exists_isHermitian_eigenvaluesInc_and_diag_eq`, `exists_isHermitian_eigenvaluesInc_and_diag_eq_iff` |
| Weighted signless Laplacian (`[1]`), classes $\mathcal{P}$ (`[3]`) and $\mathcal{I}$ | Definitions, submatrix/negation properties, canonical `WeightedGraph` & real symmetric inclusions | `Defs.lean` & `Majorization.lean`: `HasNonnegOffDiag`, `HasPureImagOffDiag`, `IsHermitianNonnegOffDiag`, `IsHermitianPureImagOffDiag`, `weightedSignlessLapMatrix`, `weightedSignlessLapMatrix_supportGraph`, `isHermitianNonnegOffDiag_weightedGraph_signlessLap`, `isHermitianNonnegOffDiag_weightedSignlessLapMatrix`, `isHermitianNonnegOffDiag_signlessLapMatrix`, `isHermitianNonnegOffDiag_of_isSymm_nonneg` |
| Equation `(6)` | Weyl's additive inequality $\lambda_j(A+B) \le \lambda_j(A) + \lambda_n(B)$ | `SpectralTools.lean`: `eigenvaluesInc_add_le`, `le_eigenvaluesInc_add`, `eigenvaluesInc_add_diagonal_le` |
| Equation `(7)` | Cauchy's interlacing principle $\lambda_j(A) \le \lambda_j(A_r)$ | `SpectralTools.lean`: `eigenvaluesInc_le_submatrix`, `eigenvaluesInc_le_leadingSubmatrix` |
| Equations `(8)`–`(9)` & $\det M_3$ criterion | Leading $3\times 3$ splitting $A_3 = D_3 + M_3$, Weyl bound, $\det M_3 = 2\mathrm{Re}(a_{12}a_{23}\overline{a_{13}})$, general $\det M_3 \ge 0$ theorem & witness outside $\mathcal{P} \cup \mathcal{I}$ | `SpectralTools.lean` & `MainTheorems.lean`: `det_fin_three_of_isHermitian_zeroDiag`, `eigenvaluesInc_one_le_zero_of_fin_three`, `diagPart_add_offDiagPart`, `eigenvaluesInc_leadingThree_le_offDiagPart_add`, `eigenvaluesInc_one_le_sortedDiag_two_of_submatrix_det_nonneg`, `exists_not_P_not_I_det_nonneg_eigenvaluesInc_one_le_sortedDiag_two` |
| Theorem 1, Equations `(3)`–`(4)` | $\lambda_2 \le a_3$ for $\mathcal{P} \cup \mathcal{I}$; $\lambda_{n-1} \ge a_{n-2}$ for $\mathcal{I}$; weighted/unweighted graph & real symmetric corollaries | `MainTheorems.lean`: `theorem_one_upper`, `theorem_one_lower`, `theorem_one`, `IsHermitianNonnegOffDiag.eigenvaluesInc_one_le_sortedDiag_two`, `IsHermitianPureImagOffDiag.eigenvaluesInc_one_le_sortedDiag_two`, `eigenvaluesInc_one_le_sortedDiag_two_weightedGraph_signlessLap`, `eigenvaluesInc_one_le_sortedDiag_two_weightedSignlessLapMatrix`, `eigenvaluesInc_one_le_sortedDiag_two_signlessLapMatrix`, `eigenvaluesInc_one_le_sortedDiag_two_of_isSymm_nonneg` |
| Equation `(10)` & skew-symmetry of $i M_r$ | Real skew-symmetry of $i M_r$, $\pm$ eigenvalue pairing, $\lambda_k(M_r) \le 0$ for $1 \le k \le \lceil r/2 \rceil$ | `MainTheorems.lean`: `I_smul_eq_map_re_of_zeroDiag_pureImag`, `re_I_smul_isSkewSymm`, `eigenvaluesInc_eq_neg_rev_of_zeroDiag_pureImag`, `I_smul_eigenvector_conjugate_pair_of_zeroDiag_pureImag`, `eigenvaluesInc_nonpos_of_zeroDiag_pureImag`, `eigenvaluesInc_nonpos_of_zeroDiag_pureImag_oneBased` |
| Theorem 2, Equation `(5)` | $\lambda_k \le a_{2k-1}$ and $\lambda_{n-k+1} \ge a_{n-2k+2}$ for $A \in \mathcal{I}$ and $1 \le k \le \lceil n/2 \rceil$ | `MainTheorems.lean`: `IsHermitianPureImagOffDiag.eigenvaluesInc_le_sortedDiag_two_mul`, `theorem_two` |
| Example 1 | $4 \times 4$ matrix $A = E - I \in \mathcal{P}$ with spectrum $(-1,-1,-1,3)$, refuting `(4)` | `Counterexamples.lean`: `exampleOneE_eigenvalues₀`, `exampleOneMatrix_eigenvaluesInc`, `exampleOne_refutes_theorem_one_lower`, `not_theorem_one_lower_for_P` |
| Example 2 | $5 \times 5$ circulant matrix $B = S^2 + S^3 \in \mathcal{P}$, $S$ eigenvalues (5th roots of 1), multiplicities $(1,2,2)$, and $\lambda_3 = 2\cos(2\pi/5) > 0 = a_5$ refuting `(5)` | `Counterexamples.lean`: `exampleTwoShift_eq_circulant`, `exampleTwoMatrix_eq_circulant`, `exampleTwoMatrix_eq_sq_add_cube`, `exampleTwoShift_eigenpairs`, `exampleTwoShift_charpoly`, `exampleTwoShift_fifth_roots_of_unity`, `exampleTwoMatrix_eigenvaluesInc`, `exampleTwoMatrix_eigenvalue_multiplicities`, `exampleTwo_refutes_theorem_two`, `not_theorem_two_for_P` |

## Building and Checking

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2205_02756'
```
