# Hyers-Ulam Stability for Differential Systems with $2\times 2$ Constant Coefficient Matrix

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Douglas R. Anderson and Masakazu Onitsuka, *Hyers-Ulam stability for differential systems with $2\times 2$ constant coefficient matrix* (`arXiv:2203.13065`, version `arXiv:2203.13065v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Hyers-Ulam stability for differential systems with $2\times 2$ constant coefficient matrix*
- **Author(s)**: Douglas R. Anderson, Masakazu Onitsuka
- **Copyright**: Copyright © 2022 Douglas R. Anderson, Masakazu Onitsuka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.13065 (`arXiv:2203.13065v1`); arXiv math.CA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, lemmas, theorems, remarks, and examples of `arXiv:2203.13065v1` on $\mathbb{R}^2$ endowed with the $\ell^\infty$ norm $\|x\|_\infty = \max(|x_1|, |x_2|)$ and induced matrix norm $\|A\|_\infty = \max_{i} \sum_{j} |a_{ij}|$, inside `namespace Papers.arxiv_2203_13065`:

1. **Definitions, Norms & Variation of Parameters** (`Papers/arxiv-2203.13065/Defs.lean`):
   - Exact and $\varepsilon$-perturbed solutions of $x'(t) = A x(t)$, Hyers-Ulam stability (`IsHyersUlamStable`), Hyers-Ulam stability with constant $K$ (`IsHUSWithConstant`), and best Hyers-Ulam stability constant (`IsBestHUSConstant`).
   - Explicit formulas for $\|x\|_\infty$, $\|A\|_\infty$, $A^{-1}$, and $\|A^{-1}\|_\infty$ for $2\times 2$ real matrices, time-reversal invariance $A \mapsto -A$, calculus of $t \mapsto e^{tA}$, and variation of parameters.
2. **Putzer's Formula & Universal Lower Bound** (`Papers/arxiv-2203.13065/PutzerAndLowerBound.lean`):
   - **Lemma 2.1**: Explicit matrix exponential formulas for $e^{tA}$ across distinct real eigenvalues $\lambda_1 \neq \lambda_2$, repeated real eigenvalue $\lambda$, and complex conjugate eigenvalues $\alpha \pm i\beta$ ($\beta > 0$).
   - **Lemma 2.2**: Lower bound $K \ge \|A^{-1}\mathbf{e}\|_\infty$ for every unit vector $\mathbf{e} \in \mathbb{R}^2$ and every HUS constant $K$, yielding $K \ge \|A^{-1}\|_\infty$.
3. **Improper Integrals & Forward-Tail Criterion** (`Papers/arxiv-2203.13065/IntegralAndTail.lean`):
   - Improper-integral evaluations on $(t, \infty)$ and $(-\infty, t]$ and the master forward-tail domination bound `isHUSWithConstant_of_Ioi_bound`.
4. **Sufficient Hyers-Ulam Stability Constants** (`StabilityRealDistinct.lean`, `StabilityRealRepeated.lean`, `StabilityDistinctAndComplex.lean`):
   - **Theorem 3.1**: Piecewise HUS constants for distinct real eigenvalues of the same sign (`StabilityRealDistinct.lean`) and repeated nonzero real eigenvalues (`StabilityRealRepeated.lean`).
   - **Theorem 3.2**: HUS constant for all distinct nonzero real eigenvalues $\lambda_1 > \lambda_2$ (`StabilityDistinctAndComplex.lean`).
   - **Theorem 3.3**: HUS constant for complex conjugate eigenvalues $\alpha \pm i\beta$ with $\alpha \neq 0$ and $\beta > 0$ (`StabilityDistinctAndComplex.lean`).
5. **Instability & Main Characterization** (`Papers/arxiv-2203.13065/InstabilityAndMain.lean`):
   - **Lemma 4.1**: Failure of Hyers-Ulam stability when $A$ has a zero eigenvalue.
   - **Lemma 4.2**: Failure of Hyers-Ulam stability when $A$ has purely imaginary eigenvalues $\pm i\beta$ ($\beta > 0$).
   - **Theorem 4.3**: Necessary and sufficient condition for Hyers-Ulam stability (all eigenvalues have nonzero real part), universal lower bound $K \ge \|A^{-1}\|_\infty$, and exact best HUS constant $\|A^{-1}\|_\infty$ when $0 < \lambda_2 \le a \le \lambda_1$, $\lambda_1 \le a \le \lambda_2 < 0$, or a repeated eigenvalue $\lambda \neq 0$ with $a = \lambda$ ($bc = 0$).
6. **Second-Order Linear Equations & Concrete Examples** (`Papers/arxiv-2203.13065/SecondOrderAndExamples.lean`):
   - **Remarks 5.1 & 5.2**: Companion-matrix and triangular-matrix reductions for $x''(t) - (\lambda_1 + \lambda_2)x'(t) + \lambda_1\lambda_2 x(t) = 0$ together with explicit HUS constants in each eigenvalue regime.
   - **Example 5.3**: Exact best HUS constants for the four concrete $2\times 2$ matrices ($K = 1$, $K = 2$, $K = 5/2$, and $K = 5$).

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations (`Papers.arxiv_2203_13065`) |
| --- | --- | --- |
| Section 1 (Definitions) | `Papers/arxiv-2203.13065/Defs.lean` | `IsSystemSolution`, `IsPerturbedSolution`, `IsHUSWithConstant`, `IsHyersUlamStable`, `IsBestHUSConstant` |
| Section 2, Lemma 2.1 | `Papers/arxiv-2203.13065/PutzerAndLowerBound.lean` | `exp_smul_distinct_real`, `exp_smul_repeated_real`, `exp_smul_complex` |
| Section 2, Lemma 2.2 | `Papers/arxiv-2203.13065/PutzerAndLowerBound.lean` | `husConstant_ge_norm_inv_mulVec_distinct_real`, `husConstant_ge_norm_inv_mulVec_repeated_real`, `husConstant_ge_norm_inv_mulVec_complex`, `husConstant_ge_norm_inv_of_forall_unit` |
| Section 3, Theorem 3.1 (distinct) | `Papers/arxiv-2203.13065/StabilityRealDistinct.lean` | `isHUSWithConstant_distinct_pos`, `isHUSWithConstant_distinct_neg` |
| Section 3, Theorem 3.1 (repeated) | `Papers/arxiv-2203.13065/StabilityRealRepeated.lean` | `isHUSWithConstant_repeated_pos`, `isHUSWithConstant_repeated_neg` |
| Section 3, Theorems 3.2 & 3.3 | `Papers/arxiv-2203.13065/StabilityDistinctAndComplex.lean` | `isHUSWithConstant_distinct_nonzero_real`, `isHUSWithConstant_distinct_opposite_sign`, `isHUSWithConstant_complex` |
| Section 4, Lemmas 4.1 & 4.2 | `Papers/arxiv-2203.13065/InstabilityAndMain.lean` | `not_isHyersUlamStable_zero_eigenvalue`, `not_isHyersUlamStable_purely_imaginary` |
| Section 4, Theorem 4.3 | `Papers/arxiv-2203.13065/InstabilityAndMain.lean` | `HasNonzeroRealPartEigenvalues`, `isHyersUlamStable_iff_nonzero_real_part`, `husConstant_ge_norm_inv`, `bestHUSConstant_ge_norm_inv`, `isBestHUSConstant_distinct_same_sign_between`, `isBestHUSConstant_repeated_diagonal` |
| Section 5, Remarks 5.1 & 5.2 | `Papers/arxiv-2203.13065/SecondOrderAndExamples.lean` | `IsSecondOrderHyersUlamStable`, `secondOrder_isHUSWithConstant_of_companion`, `secondOrder_isHUSWithConstant_of_triangular` |
| Section 5, Example 5.3 | `Papers/arxiv-2203.13065/SecondOrderAndExamples.lean` | `example_matrix_1`, `example_matrix_2`, `example_matrix_3`, `example_matrix_4` |
