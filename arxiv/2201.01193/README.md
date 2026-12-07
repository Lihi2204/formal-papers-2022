# `arxiv-2201.01193` — On an Eigenvalue Property of Summation-By-Parts Operators

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of:

> Viktor Linders, *On an eigenvalue property of Summation-By-Parts operators*, `arXiv:2201.01193` (`SBPeig.tex`).

## Formalization Notes

### 1. Implicit Section-Level Nullspace Consistency Hypothesis in Lemma 4

1. **Exact source location**: `SBPeig.tex`, Section 3, Lemma 4, lines 263–265 (with Section 3's standing assumption at line 207 and explicit proof invocations at lines 281 and 292).
2. **Mathematical explanation and counterexample**: Section 3 begins at line 207 with the standing assumption *"In this section we consider an SBP operator $D_+$ that is nullspace consistent..."*, and the proof of Lemma 4 explicitly invokes this assumption at line 281 (*"Since $D_+$ is nullspace consistent by assumption, Lemma 1 ensures that $\lambda \neq 0$"*) and line 292 (*"From nullspace consistency it follows that $\langle \vec{x}^j, \vec{w} \rangle_H = 0$"*). However, the standalone lemma statement at lines 263–265 does not repeat the hypothesis that $D_+$ is nullspace consistent (unlike Lemmas 2 and 3 in the same section, which hold unconditionally for all SBP operators). Read standalone without nullspace consistency, Lemma 4 fails at top degree $j = q$: on $[a, b] = [-1, 1]$ with $n = 2$, $q = 1$, grid $\mathbf{x} = (-1, 0, 1)^\top$, $S = 0$, $\mathbf{p}_0 = (1, 0, 0)^\top$, $\mathbf{p}_2 = (0, 0, 1)^\top$, symmetric positive definite norm matrix
   $$H = \begin{pmatrix} 3 & -2 & 0 \\ -2 & 2 & 0 \\ 0 & 0 & 1 \end{pmatrix}, \qquad D_+ = D_- = \frac{1}{2} \begin{pmatrix} -1 & 0 & 1 \\ -1 & 0 & 1 \\ -1 & 0 & 1 \end{pmatrix},$$
   every condition (A)–(E) of Definition 1 holds, $(\lambda = 0, \mathbf{w} = (0, 1, 0)^\top)$ is a complex eigenpair of $\tilde{D}_+$ with $\mathrm{Re}(\lambda) = 0$, yet $\langle \mathbf{x}^1, \mathbf{w} \rangle_H = \mathbf{x}^\top H \mathbf{w} = 2 \neq 0$.
3. **Lean 4 counterexample and formalization**: `Papers.arxiv_2201_01193.nonNullspaceConsistentSBP`, `Papers.arxiv_2201_01193.not_isNullspaceConsistent_nonNullspaceConsistentSBP`, `Papers.arxiv_2201_01193.isComplexEigenpair_zero_nonNullspaceConsistentSBP`, `Papers.arxiv_2201_01193.innerH_pow_one_nonNullspaceConsistentSBP`, and `Papers.arxiv_2201_01193.not_forall_innerH_pow_eq_zero_without_isNullspaceConsistent` in `Papers/arxiv_2201_01193/ImaginaryEigenvalues.lean`.
4. **Sharp repaired / context-explicit theorems**:
   - `Papers.arxiv_2201_01193.SBPOperator.innerH_pow_eq_zero_of_re_eq_zero`: proves $\langle \mathbf{x}^j, \mathbf{w} \rangle_H = 0$ for all $0 \le j \le q$ under Section 3's standing assumption `op.IsNullspaceConsistent`.
   - `Papers.arxiv_2201_01193.SBPOperator.innerH_pow_eq_zero_of_re_eq_zero_of_ne_zero`: proves $\langle \mathbf{x}^j, \mathbf{w} \rangle_H = 0$ for all $0 \le j \le q$ whenever $\lambda \neq 0$.
   - `Papers.arxiv_2201_01193.SBPOperator.innerH_pow_eq_zero_of_lt_order`: proves $\langle \mathbf{x}^j, \mathbf{w} \rangle_H = 0$ unconditionally (without nullspace consistency) for all sub-maximal degrees $j + 1 \le q$.

### 2. Minor Typographical Note in Definition 1

- **Location**: `SBPeig.tex`, Definition 1, item (E), line 88.
- **Note**: $\vec{x} = (x_0, \dots, x_s)^\top$ is a minor subscript typo for $(x_0, \dots, x_n)^\top$, as $\vec{x} \in \mathbb{R}^{n+1}$ is declared in line 77 (`x : Fin (n + 1) → ℝ`, `Function.Injective x`).

## Source & Attribution

- **Title**: *On an eigenvalue property of Summation-By-Parts operators*
- **Author(s)**: Viktor Linders
- **Copyright**: Copyright © 2022 Viktor Linders (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.01193v1 (`arXiv:2201.01193v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- `Papers/arxiv_2201_01193.lean`: Whole-paper umbrella module re-exporting all five modules.
- `Papers/arxiv_2201_01193/Defs.lean`: Complex eigenpairs of real matrices (`IsComplexEigenpair`), bundled and unbundled generalized upwind SBP operators (`SBPOperator`, `IsSBPOperatorPair`, Definition 1), dissipation annihilation (Equation (1)), inflow-penalized operator $\tilde{D}_+$ and SBP-SAT unique solvability (Equations (3)–(4)), nullspace consistency (Definition 2), Lemma 1, the SBP eigenvalue property (Definition 3), and `PaperLib` bridges (`Matrix.IsHurwitzStable`, `IsFSBPOperator`, `SBPOperator.ofFSBP`, `gllSBPOperator`, `trapezoidalSBPOperator`).
- `Papers/arxiv_2201_01193/Counterexample.lean`: Explicit $6 \times 6$ classical first-order SBP operator `counterexampleSBP` on $[-5/2, 5/2]$, verification of nullspace consistency and purely imaginary eigenpairs $(\pm i / \sqrt{5}, \mathbf{w}_\pm)$, and Theorem 1 (`exists_nullspaceConsistent_not_hasEigenvalueProperty`).
- `Papers/arxiv_2201_01193/ImaginaryEigenvalues.lean`: Weighted Hermitian $H$-inner product and $H$-orthonormal bases (`SBPOperator.innerH`, `SBPOperator.normH`, Remark 2), Lemma 2, conjugate-pair parity of purely imaginary eigenvalues, $H$-normality of purely imaginary eigenvalues (`SBPOperator.IsNormalEigenvalue`, Lemma 3), grid-monomial $H$-orthogonality (Lemma 4), and the $3 \times 3$ hypothesis-sharpness counterexample `nonNullspaceConsistentSBP` (see `## Formalization Notes`).
- `Papers/arxiv_2201_01193/Perturbations.lean`: Dissipation perturbation constructor (`SBPOperator.perturb`), conjugate-pair outer-product dissipation (`conjPairOuter`, `SBPOperator.unitImaginaryPerturbationS`), eigenpair preservation/shift lemmas, Theorem 2 (`SBPOperator.exists_perturbed_sbpOperator`) for arbitrary real matrix seminorms `Seminorm ℝ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)` as well as Frobenius, elementwise, and $L^\infty$ operator norms, and joint non-vacuity witness on `counterexampleSBP` (`exists_perturbed_counterexampleSBP`).
- `Papers/arxiv_2201_01193/Pseudospectral.lean`: Sharp nodal polynomial order bound `q ≤ n` (`SBPOperator.order_le_n`), pseudospectrality (`SBPOperator.IsPseudospectral`), Vandermonde uniqueness of $D_+$ (`SBPOperator.DPlus_eq_of_x_eq`), Remark 3 non-uniqueness of $H$ witness (`coupledTrapezoidalSBPOperator`), Lemma 5 (`SBPOperator.isNullspaceConsistent_pseudospectral`), Theorem 3 (`SBPOperator.hasEigenvalueProperty_pseudospectral`), and general-degree Gauss–Lobatto–Legendre witnesses (`hasEigenvalueProperty_gllSBPOperator` for all `1 ≤ n`).
