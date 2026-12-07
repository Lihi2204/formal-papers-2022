# Formalization of `arXiv:2212.01788v2`: Matrices with Cyclicly Decreasing Rows

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Title:** *On the class of matrices with rows that weakly decrease cyclicly from the diagonal*  
**Authors:** Wouter Kager and Pieter Jacob Storm  
**Source:** `LinAlg2.tex` (`arXiv:2212.01788v2`; published in *Linear Algebra and its Applications* 673, pp. 200–219, 2023, DOI `10.1016/j.laa.2023.05.013`)  
**Umbrella module:** [`Papers.arxiv_2212_01788`](Papers/arxiv_2212_01788/)

---

## Source & Attribution

- **Title**: *On the class of matrices with rows that weakly decrease cyclicly from the diagonal*
- **Author(s)**: Wouter Kager, Pieter Jacob Storm
- **Copyright**: Copyright © 2023 Wouter Kager, Pieter Jacob Storm (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.01788 (`arXiv:2212.01788v2`); DOI: https://doi.org/10.1016/j.laa.2023.05.013; Linear Algebra and its Applications 673, pp. 200–219 (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, conditions `(C1)`–`(C5)`, lemmas, theorems, remarks, Figure 1 examples (`Graph1_v1.pdf`, `Graph2_v2.pdf`), parametric constructions, and counterexamples in Sections 1, 1.1, 1.3, 2, 3, and the Appendix of the compiled TeX source (`LinAlg2.tex`, strictly through `\end{document}` at line 1361). All paper declarations live inside `namespace Papers.arxiv_2212_01788`, building on canonical `Mathlib` and `PaperLib` carriers (`Digraph`, `Digraph.SCC`, `Matrix.IsZMatrix`, `Matrix.IsMMatrix`, `Matrix.IsNonsingularMMatrix`, `Matrix.IsPMatrix`, and Farkas duality).

Two parts of the paper are expository background or open-problem commentary without theorems proved in this article:
- **Section 1.2 (Application and motivation):** outlines a stochastic ring-topology queueing model whose dynamics and throughput-equation uniqueness proofs appear in separate companion papers cited by the authors (`storm22` and `kager22`).
- **Section 4 (Conclusions):** summarizes the results of Sections 2–3 and leaves finding a simple necessary-and-sufficient `P`-matrix criterion as an open problem.

## Formalization Notes

- **Strictly negative remark in Section 3 (`LinAlg2.tex:1030-1036`, `arXiv:2212.01788v2`):**
  In the remark following , the authors observe that replacing $A \ge 0$ and $Ae > 0$ by strict entrywise negativity $A < 0$ (while retaining `(C1)` and `(C3)`) still allows the determinant-sign argument to go through, and write that the proof *"shows that all principal minors of $A$ are strictly negative, i.e., that the matrix $-A$ is a $P$-matrix."*
  - **Valid repaired statement:** The first assertion—that every nonempty principal minor of $A$ is strictly negative—holds and is proved as `Papers.arxiv_2212_01788.principalMinor_neg_of_strictNeg_of_hasPreKGaps` (equivalently $0 < (-1)^{|S|+1} \det((-A)_{S,S})$ via `Papers.arxiv_2212_01788.principalMinor_neg_eq_neg_one_pow_mul`).
  - **Counterexample to the concluding equivalence for $n \ge 2$:** Negating an $n \times n$ matrix multiplies an order-$k$ principal minor by $(-1)^k$, so for every $2$-element subset $S$, $\det((-A)_{S,S}) = (-1)^2 \det(A_{S,S}) = \det(A_{S,S}) < 0$, which contradicts the definition of a $P$-matrix whenever $2 \le n$. This is proved in general by `Papers.arxiv_2212_01788.not_isPMatrix_neg_of_two_le_of_forall_principalMinor_neg`, and witnessed concretely on $\mathrm{Fin}\,2$ under all standing and local hypotheses of the remark by `Papers.arxiv_2212_01788.strictNeg_neg_not_isPMatrix_counterexample` using
    $$A = \begin{bmatrix} -1 & -2 \\ -2 & -1 \end{bmatrix},$$
    which is strictly entrywise negative, satisfies `(C1)` and `(C3)` (with $k = 0$), has strictly negative nonempty principal minors ($-1$ and $-3$), and satisfies $\det(-A) = -3 < 0$, so $-A$ is not a $P$-matrix.

---

## Module Overview

All declarations introduced by this paper live in `namespace Papers.arxiv_2212_01788`.

| Section(s) in `LinAlg2.tex` | Lean module | Summary of formalized content |
| :--- | :--- | :--- |
| Sections 1, 1.1, 1.3, 2.3 | [`Basic.lean`](Papers/arxiv_2212_01788/Basic.lean) | Cyclic step distance $d(i, j)$ (`cyclicStepDist`), ordered principal submatrices and subvectors (`submatrixOrder`, `subvecOrder`), condition `(C1)` (`IsCyclicRowDecreasing`), gap matrix $K$ (`cyclicGapMatrix`) and gap digraph $\mathscr{G}(A)$ (`cyclicGapDigraph`), strong connectivity of $[A]_{CC}$ on closed SCCs (`closedSCC_submatrixOrder_isStronglyConnected`), semi-positivity (`IsSemiPositive`), and Plemmons' Condition K33 (`isNonsingularMMatrix_of_isZMatrix_of_isSemiPositive`). |
| Sections 2.1–2.2 | [`SupportAndDecomposition.lean`](Papers/arxiv_2212_01788/SupportAndDecomposition.lean) | Vanishing on open SCCs (`eq_zero_of_mem_inessentialSet`, ), strict positivity on a closed SCC (`exists_isSink_forall_pos_of_nonneg_ne_zero`, ), closed-SCC restriction and extension (`submatrixOrder_transpose_mulVec_const_of_isSink`, `transpose_mulVec_eq_const_of_submatrixOrder`, , ), fundamental/null closed SCCs (`IsFundamentalClosedSCC`, `IsNullClosedSCC`, `IsFundamentalSolution`, `IsNullVectorFor`), and conditional solution decomposition (`transpose_mulVec_eq_const_iff_fundamental_add_null`, ). |
| Section 2.3 (+ Section 2.2) | [`ExistenceAndUniqueness.lean`](Papers/arxiv_2212_01788/ExistenceAndUniqueness.lean) | Farkas duality (`xor_exists_nonneg_transpose_mulVec_eq_one`), Abel summation-by-parts (`mulVec_add_one_eq_sum_diff`) and Motzkin solvability for $Ae > 0$ / $Ae < 0$ (`exists_nonneg_transpose_mulVec_eq_one`, `exists_nonpos_transpose_mulVec_eq_one`, ), single-class uniqueness and strict sign (`eq_of_transpose_mulVec_eq_one_of_isStronglyConnected`, `forall_neg_or_forall_pos_of_transpose_mulVec_eq_one_of_isStronglyConnected`, ), and unconditional solution decomposition (`transpose_mulVec_eq_const_iff_fundamental_add_null_unconditional`). |
| Sections 1.1, 2.4 | [`MainDeterminant.lean`](Papers/arxiv_2212_01788/MainDeterminant.lean) | Existence of closed SCCs (`exists_isSink_cyclicGapDigraph`), singularity and determinant-sign theorems (`det_eq_zero_of_two_isSink_or_isNullClosedSCC`, `nonneg_det_pos_or_nonpos_det_neg_of_unique_isSink`, , ), exhaustive four-way classification (`cyclicRowDecreasing_classification`), $Ae > 0$ and $Ae < 0$ characterizations, Motzkin's theorem (`det_nonneg_of_nonneg_of_isCyclicRowDecreasing`, `det_pos_of_nonneg_of_isStrictlyCyclicRowDecreasing`), row-monotone $\pm 1$ reduction (`IsCyclicRowIncreasing`, `exists_sign_diagonal_mul_isCyclicRowDecreasing`), and Figure 1 / classification witnesses. |
| Section 3 | [`PMatrixCriteria.lean`](Papers/arxiv_2212_01788/PMatrixCriteria.lean) | Condition `(C2)` (`IsStrongMotzkin`, `isPMatrix_of_nonneg_of_isStrongMotzkin`), condition `(C3)` (`HasPreKGaps`), weakened `P`-matrix criterion (`isPMatrix_of_hasPositiveDiagSubNegSum_of_hasPreKGaps`) and nonnegative theorem (`isPMatrix_of_nonneg_of_mulVec_one_pos_of_hasPreKGaps`, ), strictly negative minor bounds and counterexample (`principalMinor_neg_of_strictNeg_of_hasPreKGaps`, `strictNeg_neg_not_isPMatrix_counterexample`), constant-row equivalence (`isPMatrix_iff_hasPreKGaps_of_rowConst`), $3 \le n$ non-necessity of `(C3)` (`not_hasPreKGaps_and_isPMatrix_of_diag_eq_finRotate`), condition `(C4)` (`diagRunLength`, `HasNecessaryPMatrixCond`, `hasNecessaryPMatrixCond_of_isPMatrix`), and the $5 \times 5$ counterexample (`cFourCounterexample`, `not_isPMatrix_cFourCounterexample`). |
| Appendix | [`AppendixDirectProof.lean`](Papers/arxiv_2212_01788/AppendixDirectProof.lean) | Pre-gap sets and reachability (`preGapSet`, `preGapStep`, `preGapReach`), directed walk equivalences, condition `(C5)` (`PreGapConnected`, `unique_isSink_iff_preGapConnected`), and the direct continuity/summation-by-parts proof of $\det A > 0$ (`det_pos_of_mulVec_one_pos_of_preGapConnected`, ). |

---

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2212_01788'
```
