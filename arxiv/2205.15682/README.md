# Solutions of the Matrix Equation $p(X)=A$, with Polynomial Function $p(\lambda)$ over Field Extensions of $\mathbb{Q}$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Section 7, "Remark on complex solutions" (`arXiv:2205.15682v1`, lines 993–994)

#### Statement in Source
In Section 7, immediately following Theorem 7.1, the "Remark on complex solutions" states:

> "With the notation as in the statement of the theorem, let $\mathbb{H}$ be the smallest field extension of $\mathbb{Q}$ for which the following holds: for each root $\lambda_j$ of some $g_k(\lambda)$ there is a solution $\mu \in \mathbb{H}(\lambda_j)$ with $p(\mu) = \lambda_j$. Suppose in addition that there is a complex solution $X$ of $p(X) = A$. Then there is a solution $X$ of $p(X) = A$ over $\mathbb{H}$."

#### Note
When $A$ has a Jordan block of size $d_j > 1$, the existence of a complex solution $X \in \mathbb{C}^{n \times n}$ to $p(X) = A$ together with fiber solutions $\mu_j \in \mathbb{H}(\lambda_j)$ to $p(\mu_j) = \lambda_j$ does not imply the existence of a solution over $\mathbb{H}$. A complex solution $X$ may use a root $\tilde{\mu}_j \in \mathbb{C} \setminus \mathbb{H}(\lambda_j)$ with $p'(\tilde{\mu}_j) \neq 0$, whereas the unique root $\mu_j \in \mathbb{H}(\lambda_j)$ satisfies $p'(\mu_j) = 0$ and fails the determinant condition $\det(\Delta p(X_{1,j}, X_{1,j})) \neq 0$ needed to solve the higher-order block-Toeplitz equations over $\mathbb{H}$.

#### Formalized Counterexample
In `Papers/arxiv_2205_15682/NonderogatorySolver.lean`, `Papers.arxiv_2205_15682.erratum_complex_solutions_counterexample` proves over $\mathbb{Q}$ for
$$A = \begin{bmatrix} 0 & 1 \\ 0 & 0 \end{bmatrix} = J_2(0), \qquad p(\lambda) = \lambda^4 + \lambda^2 \in \mathbb{Q}[\lambda]:$$
1. $A$ is nonderogatory with characteristic and minimal polynomial $\lambda^2$ and unique eigenvalue $\lambda_1 = 0$.
2. The minimal field extension $\mathbb{H} \supseteq \mathbb{Q}$ containing a root of $p(\mu) = 0$ is $\mathbb{H} = \mathbb{Q}$ itself (since $p(0) = 0$).
3. Over $\mathbb{C}$, the matrix $X_{\mathbb{C}} = \begin{bmatrix} i & i/2 \\ 0 & i \end{bmatrix}$ satisfies $p(X_{\mathbb{C}}) = X_{\mathbb{C}}^4 + X_{\mathbb{C}}^2 = A$ (using the root $\tilde{\mu} = i \notin \mathbb{Q}$, where $p'(i) = -2i \neq 0$).
4. Over $\mathbb{H} = \mathbb{Q}$, no matrix $X \in \mathbb{Q}^{2 \times 2}$ satisfies $p(X) = A$ (the only rational root of $\mu^4 + \mu^2 = 0$ is $\mu = 0$, which forces $X_1 = 0$ and makes $\Delta p(0, 0)(X_2) = 0 \neq 1$).

#### Amended Statement
The remark holds under the additional hypothesis that $A$ is a *simple* matrix ($d_j = 1$ for all $j$), in which case no higher-order block-Toeplitz equations arise and Proposition 6.1 directly yields a solution over $\mathbb{H}$. This is formalized in `Papers.arxiv_2205_15682.remark_complex_solutions_repaired`.

### 2. Section 9, Example 2 (`arXiv:2205.15682v1`, lines 1225–1228)

#### Statement in Source
In Section 9, Example 2, after constructing $T = P \oplus P$ with $P = \begin{bmatrix} 1 & 0 \\ -2 & 2 \end{bmatrix}$ and $Y = \begin{bmatrix} X_1 & X_2 \\ 0 & X_1 \end{bmatrix}$ with $X_1 = \begin{bmatrix} 2 & 1/2 \\ -4 & 0 \end{bmatrix}$ and $X_2 = \frac{1}{12} \begin{bmatrix} -2 & -1 \\ 8 & 2 \end{bmatrix}$, the source displays $X = T^{-1} Y T$ as:
$$X = \begin{bmatrix} 1 & 1 & 0 & -\tfrac{1}{16} \\ -1 & 1 & \tfrac{1}{16} & 0 \\ 0 & 0 & 1 & 1 \\ 0 & 0 & -1 & 1 \end{bmatrix}.$$

#### Note
Computing $P^{-1} X_2 P = \begin{bmatrix} 1 & 0 \\ 1 & 1/2 \end{bmatrix} \begin{bmatrix} -1/6 & -1/12 \\ 2/3 & 1/6 \end{bmatrix} \begin{bmatrix} 1 & 0 \\ -2 & 2 \end{bmatrix} = \begin{bmatrix} 0 & -1/6 \\ 1/6 & 0 \end{bmatrix}$ yields off-diagonal entries $\mp \frac{1}{6}$ rather than $\mp \frac{1}{16}$. With $\mp \frac{1}{16}$, the $(1, 3)$ entry of $X^3$ is $\frac{3}{8}$ rather than $1$.

#### Formalized Verification and Repair
In `Papers/arxiv_2205_15682/Examples.lean`, `Papers.arxiv_2205_15682.example2_rational_cbrt_4x4` verifies that $X_{\mathrm{printed}}^3 \neq A$ for the printed matrix with $\mp \frac{1}{16}$, and proves that the corrected matrix
$$X_{\mathrm{sol}} = \begin{bmatrix} 1 & 1 & 0 & -\tfrac{1}{6} \\ -1 & 1 & \tfrac{1}{6} & 0 \\ 0 & 0 & 1 & 1 \\ 0 & 0 & -1 & 1 \end{bmatrix}$$
satisfies $T X_{\mathrm{sol}} = Y T$ and $X_{\mathrm{sol}}^3 = A$.

## Source & Attribution

- **Title**: *Solutions of the matrix equation $p(X)=A$, with polynomial function $p(\lambda)$ over field extensions of $\mathbb{Q}$*
- **Author(s)**: Gilbert Groenewald, Dawie Janse van Rensburg, Andre Ran, Madelein van Straaten, Frieda Theron
- **Copyright**: Copyright © 2022 Gilbert Groenewald, Dawie Janse van Rensburg, Andre Ran, Madelein van Straaten, Frieda Theron (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2205.15682> (`arXiv:2205.15682v1`); arXiv math.FA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (<https://creativecommons.org/licenses/by/4.0/>, legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
- **Axioms**: Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Overview and Scope

This Lean 4 formalization covers all definitions, propositions, theorems, remarks, special cases,
and worked examples of `arXiv:2205.15682v1` (Sections 1–9), proving every result under standard
Lean axioms without `sorry` or custom axioms:

1. **Companion-Jordan Canonical Form (Section 2):** Definition of the block-upper-triangular
   companion-Jordan blocks $C_j = I_{d_j} \otimes C_{g_j} + N \otimes I_{k_j}$, explicit
   polynomial-chain intertwiners and Hankel–Bézout matrices, and full existence and uniqueness up
   to block permutation over any field of characteristic zero (`Theorem 2.1`).
2. **Block Upper-Triangular Divided Differences, Linear Matrix Equations, and Block Toeplitz
   Structure (Sections 3–5):** Polynomial action on block upper-triangular matrices via
   $\Delta p(W, Y)(Z)$ (linearity, constant annihilation, Leibniz product rule, chain rule, block
   inverse formula, divided-difference identity, monomial formulas, and Sylvester invertibility for
   $p(\lambda) = \lambda^2$), Kronecker vectorization (`Lemma 4.1`) and subfield descent, and
   block upper-triangular Toeplitz structure of every solution when $A$ is nonderogatory
   (`Proposition 5.1`).
3. **Nonderogatory and Simple Matrices, Drazin's Construction (Section 6):** Characterization of
   nonderogatory and simple matrices, necessity of fiber solvability $p(\mu) = \lambda_0$ in
   $\mathbb{H}(\lambda_0)$, Drazin's explicit bijection between fiber roots and companion-block
   solutions, and existence of solutions for simple matrices (`Proposition 6.1`).
4. **Nonderogatory Solver and Main Theorems (Sections 1 & 7):** Invertibility of the Kronecker
   divided-difference operator (`Remarks (1)–(4)`), unique and infinitely many recursive
   block-Toeplitz extensions, necessity and sufficiency with exact solution count $\prod_j m_j$
   (`Theorem 1.1` and `Theorem 7.1(i)–(v)`), derogatory remarks, and a verified counterexample and
   adjusted formulation for the Section 7 remark on complex solutions (see `## Formalization Notes`).
5. **Special Case $X^\ell = A$ and Worked Examples (Sections 1, 8, & 9):** The Section 1 square-root
   example, Section 8 analysis of $X^\ell = A$ (including $J_2(0)$ and $J_2(0) \oplus (0)$), and
   all four Section 9 rational matrix equation examples.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|---|---|---|
| Section 1 (, Example) | `Papers.arxiv_2205_15682.NonderogatorySolver`, `Papers.arxiv_2205_15682.Examples` | `thm_main_intro`, `example_intro_sqrt_jordan` |
| Section 2 (, Theorem 2.1) | `Papers.arxiv_2205_15682.CompanionChains`, `Papers.arxiv_2205_15682.CompanionJordan`, `Papers.arxiv_2205_15682.CompanionJordanForm` | `rowCompanion`, `companionJordanBlockFin`, `companionJordanIntertwiner`, `hankelBezoutMat`, `companionJordanFormFin`, `companionJordanForm_exists`, `companionJordanForm_unique` |
| Section 3 | `Papers.arxiv_2205_15682.BlockDivDiffAndToeplitz` | `deltaPoly`, `aeval_blockUpperTriangular`, `deltaPoly_mul`, `deltaPoly_comp`, `inv_aeval_blockUpperTriangular`, `aeval_sub_aeval_eq_deltaPoly`, `deltaPoly_eq_sum` |
| Section 4 (, Lemma 4.1) | `Papers.arxiv_2205_15682.BlockDivDiffAndToeplitz` | `axb_eq_iff_kronecker_mulVec`, `sum_axb_eq_iff_kronecker_mulVec`, `exists_sum_axb_eq_over_subfield` |
| Section 5 (, Proposition 5.1) | `Papers.arxiv_2205_15682.BlockDivDiffAndToeplitz` | `upperToeplitzMatrixFin`, `IsBlockUpperToeplitz`, `blockDiagonal_commute_of_coprime_charpoly`, `commute_companionJordanBlockFin_iff`, `prop_formofX` |
| Section 6 (, Proposition 6.1) | `Papers.arxiv_2205_15682.DrazinSimpleCase` | `IsNonderogatory`, `IsSimpleMatrix`, `prop_Drazin_i`, `drazinCompanionMat`, `drazinCompanionSolEquiv`, `prop_Drazin_simple` |
| Section 7 (, Theorem 7.1, Remarks) | `Papers.arxiv_2205_15682.BlockToeplitzSolver`, `Papers.arxiv_2205_15682.NonderogatorySolver` | `kronDivDiffMat`, `isUnit_kronDivDiffMat_iff_bivariateDivDiff_ne_zero`, `existsUnique_upperToeplitz_sol_of_isUnit`, `infinite_upperToeplitz_sol_of_not_isUnit`, `thm_main_i`–`thm_main_v`, `remark_derogatory_block_sufficient`, `erratum_complex_solutions_counterexample`, `remark_complex_solutions_repaired` |
| Section 8 (, $X^\ell = A$) | `Papers.arxiv_2205_15682.Examples` | `special_case_sqrt_unique_of_disjoint_spectrum`, `special_case_sqrt_J2_zero_unsolvable`, `special_case_sqrt_J2_oplus_zero_derogatory`, `special_case_lth_root_eigenvalue_condition` |
| Section 9 (, Examples 1–4) | `Papers.arxiv_2205_15682.Examples` | `example1_rational_sqrt_6x6`, `example2_rational_cbrt_4x4`, `example3_rational_cubic_6x6`, `example4_jordan_5x5_cubic` |
| Barrel export | `Papers.arxiv_2205_15682` | Re-exports all modules above |
