# Error Bound for the Linear Complementarity Problem using Plus Function

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Bharat Kumar, Deepmala, A. Dutta, and A. K. Das, *"Error Bound for the Linear Complementarity Problem using Plus Function"*, `arXiv:2209.00377`.

## Formalization Notes

The notes below record minor statement, notation, and arithmetic discrepancies identified in the compiled LaTeX source (`main.tex`, `arXiv:2209.00377`) during formalization in Lean 4, together with how each item is resolved and verified.

### 1. Matrix `ℓ∞` Norm Convention (`main.tex:202` vs. `main.tex:241, 307, 332`)

- **Source text**: Section 1 (`main.tex:202`) defines the matrix norm $\|A\|_\infty = \max_{i,j} |A_{ij}|$ (the entrywise maximum norm). However, the proof of Theorem 3.1 (Section 3, Eq. (3.1); `main.tex:307` and `main.tex:332`) applies the submultiplicative bound $|(Av)_i| \le \|A\|_\infty \|v\|_\infty$, which holds for the induced $\ell_\infty$ operator norm $\|A\|_\infty = \max_i \sum_j |A_{ij}|$, not the entrywise maximum norm.
- **Counterexample**: For the $2 \times 2$ P-matrix $A = \begin{bmatrix} 2 & 2 \\ 1 & 2 \end{bmatrix}$, $q = \begin{bmatrix} -12 \\ -9 \end{bmatrix}$ (unique LCP solution $z = \begin{bmatrix} 3 \\ 3 \end{bmatrix}$), and $d = \begin{bmatrix} 4 \\ 4 \end{bmatrix}$, the entrywise maximum norm is $2$ while $\|d - (d - (Ad + q))_+\|_\infty = 4$ and $\|z - d\|_\infty = 1$, giving
  $$\frac{1}{1 + \max_{i,j}|A_{ij}|}\,\|p(d)\|_\infty = \frac{4}{3} > 1 = \|z - d\|_\infty.$$
- **Resolution**: Theorems 3.1, 3.2, 3.4, and 3.5 use the induced $\ell_\infty$ operator norm `Matrix.linftyOpNorm A = max_i ∑_j |A_{ij}|`, and the counterexample is formalized in `Papers.arxiv_2209_00377.counterexample_entrywise_max_norm_error_bound`.

### 2. Real Eigenvalues in `σ(A)` (`main.tex:418`)

- **Source text**: Section 3 (`main.tex:418`) defines $\sigma(A) = \min\{\gamma(A_{\mu\mu}) : \mu \subseteq \{1,\dots,n\}\}$, where $\gamma(A_{\mu\mu})$ is described as the smallest eigenvalue of the principal submatrix $A_{\mu\mu}$.
- **Clarification**: A general (non-symmetric) real P-matrix can have principal submatrices of size $\ge 2$ whose eigenvalues are non-real complex conjugate pairs, whereas every $1 \times 1$ principal submatrix $[A_{ii}]$ has the real diagonal entry $A_{ii} > 0$ as an eigenvalue. Accordingly, `minPrincipalEigenvalue A` takes the minimum over all real eigenvalues of all nonempty principal submatrices of $A$.

### 3. Denominator Typo in Corollary 3.2 (`main.tex:468`)

- **Source text**: Corollary 3.2 (Section 3; `main.tex:456-470`) states that for an H-matrix $A$ with positive diagonal entries and any vector $e > 0$ with $e_1 = \bar{A}^{-1} e$,
  $$\beta(A) \ge \frac{(\min_i e_i)(\min_i (e_1)_i)}{(\min_j (e_1)_j)^2}.$$
- **Counterexample**: For $A = \operatorname{diag}(1, 2)$ (an H-matrix with positive diagonal entries and $\beta(A) = 1$) and $e = \begin{bmatrix} 2 \\ 2 \end{bmatrix} > 0$, we have $\bar{A} = A$ and $e_1 = \bar{A}^{-1} e = \begin{bmatrix} 2 \\ 1 \end{bmatrix}$, so the printed formula gives $\frac{2 \cdot 1}{1^2} = 2 > 1 = \beta(A)$. In the cited result of Mathias and Pang (1990), the denominator is $(\max_j (e_1)_j)^2$.
- **Resolution**: `Papers.arxiv_2209_00377.hMatrix_comparison_inv_pos_and_pMatrixConstant_ge` uses $(\max_j (e_1)_j)^2$ in the denominator, and the counterexample to $(\min_j (e_1)_j)^2$ is formalized in `Papers.arxiv_2209_00377.counterexample_hmatrix_min_denom`.

### 4. Non-degeneracy Hypothesis in Theorem 3.5 (`main.tex:514-523`)

- **Source text**: Theorem 3.5 (Section 3; `main.tex:514-523`) states the relative error bound for a diagonal P-matrix with $\|(-q)_+\|_\infty$ in the denominator, omitting the non-degeneracy hypothesis $(-q)_+ \ne 0$ that was stated explicitly in Theorem 3.2 (`main.tex:379`).
- **Resolution**: `Papers.arxiv_2209_00377.diagonal_plus_residual_relative_error_bound` includes `hq : plusVec (-q) ≠ 0`, matching Theorem 3.2 (`plus_residual_relative_error_bound`).

### 5. Numerical Values in the Section 4 Example (`main.tex:552-571`)

- **Source text**: For $A = \begin{bmatrix} 4 & 1 & 2 \\ 3 & 5 & -1 \\ -1 & -2 & 7 \end{bmatrix}$, Section 4 (`main.tex:552-571`) prints:
  1. $\gamma(A_{\delta\delta}) = 4.5$ for $\delta = \{1, 3\}$, $A_{\delta\delta} = \begin{bmatrix} 4 & 2 \\ -1 & 7 \end{bmatrix}$ (`main.tex:552`). Its characteristic polynomial is $\mu^2 - 11\mu + 30 = (\mu - 5)(\mu - 6)$, whose smallest eigenvalue is $5$.
  2. $\sigma(A) = \frac{9 - \sqrt{13}}{2} \approx 2.69722436$ (`main.tex:554`), computed as the minimum over proper ($1 \times 1$ and $2 \times 2$) principal submatrices only. Including the full $3 \times 3$ principal submatrix $A$ itself ($\{1, 2, 3\}$), whose characteristic polynomial $\mu^3 - 16\mu^2 + 80\mu - 110$ takes value $-6$ at $\mu = 2$ and $+9$ at $\mu = \frac{9 - \sqrt{13}}{2}$, yields a real eigenvalue in $(2, \frac{9 - \sqrt{13}}{2})$ (approximately $2.2573$), so $2 < \sigma(A) < \frac{9 - \sqrt{13}}{2}$.
  3. $\|A\|_\infty = 7$ (`main.tex:559`), using the entrywise maximum norm rather than the induced $\ell_\infty$ operator norm $\|A\|_\infty = \max\{7, 9, 10\} = 10$.
  4. The upper bound $\frac{1 + \|A\|_\infty}{\beta(A)} \le \frac{8}{2.69722436}$ (`main.tex:566`), which substitutes $\sigma(A)$ in place of $\beta(A)$ despite $\beta(A) \le \sigma(A)$ (Theorem 3.3, `main.tex:558`). Using a lower bound $0 < t_3 \le \beta(A)$ gives the valid upper bound $\frac{1 + \|A\|_\infty}{\beta(A)} \le \frac{1 + \|A\|_\infty}{t_3}$.
- **Resolution**: All exact invariants for `exampleMatrixA` and the valid two-sided plus-residual error bound are formalized in `Papers.arxiv_2209_00377.DiagonalAndExample` (`exampleMatrixA_isPMatrix`, `exampleMatrixA_linftyOpNorm`, `exampleMatrixA_twoByTwo_charpoly_eval`, `exampleMatrixA_full_charpoly_eval`, `exampleMatrixA_minPrincipalEigenvalue_bounds`, and `exampleMatrixA_plus_residual_error_bound`).

## Source & Attribution

- **Title**: Error Bound for the Linear Complementarity Problem using Plus Function
- **Authors**: Bharat Kumar, Deepmala, A. Dutta, A. K. Das
- **Copyright**: Copyright © 2022 Bharat Kumar, Deepmala, A. Dutta, A. K. Das (retained by the original authors under CC BY 4.0)
- **Source**: `arXiv:2209.00377v1` (`https://arxiv.org/abs/2209.00377`, `math.OC`, 2022-09-01)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, `https://creativecommons.org/licenses/by/4.0/`; full legal text at `https://creativecommons.org/licenses/by/4.0/legalcode`)
- **Disclaimer of Warranties**: The original paper and this adaptation are provided as-is without warranties of any kind (see Section 5 of CC BY 4.0 at `https://creativecommons.org/licenses/by/4.0/legalcode`).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2209_00377.lean`, `Papers/arxiv_2209_00377/*.lean`, and `Papers/arxiv_2209_00377/README.md`) is an AI-generated adaptation translating the mathematical definitions, theorems, proofs, and numerical example of `arXiv:2209.00377` into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

All formalizable compiled mathematical statements in `main.tex` (up to `\end{document}`) are formalized and proved unconditionally under standard Lean axioms inside `namespace Papers.arxiv_2209_00377` on shared canonical carriers (`Matrix.IsPMatrix`, `Matrix.IsHMatrix`, `Matrix.comparisonMatrix`, `Complementarity.IsLCPSolution`, `Matrix.linftyOpNorm`, `Matrix.pMatrixConstant`). See `## Formalization Notes` for minor typographical and arithmetic discrepancies in the source preprint documented alongside formal counterexamples.

### Module Structure

- **[`Papers/arxiv_2209_00377.lean`](Papers/arxiv_2209_00377/)**: Root export module re-exporting all paper formalization modules.
- **[`Papers/arxiv_2209_00377/PlusResidual.lean`](Papers/arxiv_2209_00377/PlusResidual.lean)**:
  - Scalar and componentwise plus functions `plusScalar` and `plusVec` (`z_+ = max(0, z)`, Definition 2.1).
  - Plus-function LCP residual `lcpPlusResidual A q d = d - (d - (A *ᵥ d + q))_+` and residual characterization `norm_lcpPlusResidual_eq_zero_iff_isLCPSolution` (`‖p(d)‖ = 0 ↔ IsLCPSolution A q d`, Section 1 & Remark 3.1).
  - Two-sided Mathias–Pang solution norm bounds `mathias_pang_solution_norm_bounds` (`β(A⁻¹) ‖(-q)_+‖ ≤ ‖z‖ ≤ β(A)⁻¹ ‖(-q)_+‖`, Lemma 2.1).
  - Global two-sided absolute error bound `plus_residual_error_bound` (Theorem 3.1) and relative error bound `plus_residual_relative_error_bound` when `(-q)_+ ≠ 0` (Theorem 3.2).
  - Counterexample `counterexample_entrywise_max_norm_error_bound` showing why `‖A‖_∞` must be the induced `ℓ∞` operator norm rather than the entrywise maximum norm.
- **[`Papers/arxiv_2209_00377/SpectralBounds.lean`](Papers/arxiv_2209_00377/SpectralBounds.lean)**:
  - Principal submatrices `principalSubmatrix` and smallest real principal eigenvalue `minPrincipalEigenvalue` (`σ(A)`).
  - Upper bound `pMatrixConstant_le_minPrincipalEigenvalue` (`β(A) ≤ σ(A)`, Theorem 3.3).
  - Recursive lower bound `pMatrixConstant_ge_mathiasPangSeq` (`β(A) ≥ t_n` for nondiagonal P-matrices and `λ ∈ (0, 1)`, Corollary 3.1).
  - H-matrix lower bound `hMatrix_comparison_inv_pos_and_pMatrixConstant_ge` (`β(A) ≥ (min_i e_i)(min_i (e_1)_i) / (max_j (e_1)_j)^2`, Corollary 3.2) and counterexample `counterexample_hmatrix_min_denom` to the printed `(min_j (e_1)_j)^2` denominator.
- **[`Papers/arxiv_2209_00377/DiagonalAndExample.lean`](Papers/arxiv_2209_00377/DiagonalAndExample.lean)**:
  - Explicit constants `β(A) = min_i A_{ii}`, `σ(A) = min_i A_{ii}`, and `β(A⁻¹) = (max_i A_{ii})⁻¹` for diagonal P-matrices.
  - Specialized absolute and relative error bounds `diagonal_plus_residual_error_bound` (Theorem 3.4) and `diagonal_plus_residual_relative_error_bound` (Theorem 3.5).
  - Section 4 `3 × 3` P-matrix `exampleMatrixA`, verification of P-matrix property (`exampleMatrixA_isPMatrix`), induced `ℓ∞` operator norm (`exampleMatrixA_linftyOpNorm`), spectral bounds (`exampleMatrixA_minPrincipalEigenvalue_bounds`), computable lower bound `t_3 ≤ β(A)`, and global plus-residual error bound (`exampleMatrixA_plus_residual_error_bound`).
