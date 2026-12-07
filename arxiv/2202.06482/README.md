# Splitting Numerical Integration for Matrix Completion (`arXiv:2202.06482v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in Qianqian Song, *Splitting numerical integration for matrix completion* (`arXiv:2202.06482v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record three mathematical discrepancies identified while formalizing Qianqian Song, *Splitting numerical integration for matrix completion* (`arXiv:2202.06482v1`, `main.tex`). Each item is accompanied by a compiling counterexample in [MatrixCompletion.lean](Papers/arxiv_2202_06482/MatrixCompletion.lean) under all standing assumptions of the paper (`m ≥ n ≥ r`, column-orthonormal `U_0, V_0`, nonsingular `S_0`) and the sharp amended theorem proved in [Algorithm.lean](Papers/arxiv_2202_06482/Algorithm.lean), [Convergence.lean](Papers/arxiv_2202_06482/Convergence.lean), and [MatrixCompletion.lean](Papers/arxiv_2202_06482/MatrixCompletion.lean).

### 1. Gradient Sign in Algorithm 1 Step 2 (`main.tex`, line 703)

- **Source statement**: In `main.tex` (lines 349 and 444), the paper defines the descent direction $\dot{\bfA} \triangleq \nabla \bfA = -\nabla f(\bfY) = \bfM - \bfY$. In Algorithm 1 (, Step 2, line 703), the displayed pseudocode instead writes $\dot{\bfA} = \nabla f(X_{i-1})$ (using $X_{i-1}$ for $\bfY_{i-1}$ and omitting the minus sign).
- **Counterexample**: Taking $\bfM = \mathrm{diag}(3, 1)$, $r = 1$, $\bfU_0 = \bfV_0 = (1, 0)^T$, and $\bfS_0 = (1)$, using $+\nabla f(\bfY_0) = \bfY_0 - \bfM$ yields $\bfK = \bfU_0\bfS_0 + (\bfY_0 - \bfM)\bfV_0 = (-1, 0)^T$ and $\bfY_1 = -\bfY_0$, which increases the squared Frobenius error from $\|\bfY_0 - \bfM\|_F^2 = 5$ to $\|\bfY_1 - \bfM\|_F^2 = 17$ (verified in `Papers.arxiv_2202_06482.counterexample_positive_grad_sign`).
- **Formalization**: Using the descent direction $\dot{\bfA} = -\nabla f(\bfY_{i-1}) = \bfM - \bfY_{i-1}$ (consistent with `main.tex`, lines 349 and 444) restores the telescoping identities $\bfK = \bfM\bfV_{i-1}$, $\bfL = \bfM^T\bfU_i$, and $\bfY_i = \bfU_i\bfU_i^T\bfM$, under which Theorems 2, 3, and 4 hold (`IsSNIStep`, `sniStep`).

### 2. Strict vs. Non-Strict Inequality at Stationary Points in Theorems 2, 3, and 4 (`main.tex`, lines 611–646 and 756–766)

- **Source statement**: In the prose preceding Theorems 3 and 4 (`main.tex`, lines 633 and 754), the paper states that the error decreases monotonically *"until convergence"*, whereas the displayed formulas in Theorem 2 (, line 620), Theorem 3 (, lines 637 and 644), and Theorem 4 (, line 763) write strict inequalities ($>$) for all iterates without requiring $\bfY_i \neq \bfY_{i-1}$.
- **Counterexample**: For $\bfM = \bfI_2$, $r = 1$, $\bfU_0 = \bfV_0 = (1, 0)^T$, and $\bfS_0 = (1)$ (which satisfies all standing assumptions $m \ge n > r$, $\bfU_0^T\bfU_0 = \bfV_0^T\bfV_0 = \bfI_1$, and $\det(\bfS_0) = 1 \neq 0$), one step of Algorithm 1 yields $\bfY_1 = \bfY_0$, so $\|\bfY_1 - \bfM\|_F = \|\bfY_0 - \bfM\|_F = 1$ (verified in `Papers.arxiv_2202_06482.counterexample_stationary_point`).
- **Formalization**: Non-strict monotonicity ($\le$) holds unconditionally for every step (`thm_fullobservation_le`, `thm_subspace_right_le`, `thm_subspace_left_le`, `thm_convergence_le`), and strict decrease ($<$) holds if and only if the iterate (respectively subspace projector) strictly changes (`thm_fullobservation_lt_iff`, `thm_subspace_right_lt_iff`, `thm_subspace_left_lt_iff`, `thm_convergence_lt_iff`).

### 3. Iteration Index Bound for Left-Subspace Monotonicity in Theorem 3 (`main.tex`, line 637)

- **Source statement**: Theorem 3 (, line 637) asserts $\|\bfU_{i-1}\bfU_{i-1}^T\bfM - \bfM\|_F > \|\bfU_i\bfU_i^T\bfM - \bfM\|_F$ for all $i \ge 1$.
- **Counterexample**: At $i = 1$, Algorithm 1 updates $\bfU_1$ from $\bfK = \bfM\bfV_0$, which depends on $\bfV_0$ rather than $\bfU_0$. Taking $\bfM = \mathrm{diag}(2, 1)$, $r = 1$, $\bfU_0 = (1, 0)^T$, $\bfV_0 = (0, 1)^T$, and $\bfS_0 = (1)$ gives $\bfU_1 = (0, 1)^T$, so $\|\bfU_0\bfU_0^T\bfM - \bfM\|_F^2 = 1 < 4 = \|\bfU_1\bfU_1^T\bfM - \bfM\|_F^2$ (verified in `Papers.arxiv_2202_06482.counterexample_subspace_left_step_one`).
- **Formalization**: At $i = 1$, the algorithm satisfies $\|\bfU_1\bfU_1^T\bfM - \bfM\|_F \le \|\bfM\bfV_0\bfV_0^T - \bfM\|_F$ (`thm_subspace_left_step_one`), while for all $i \ge 2$ (where $\bfY_{i-1} = \bfU_{i-1}\bfU_{i-1}^T\bfM$), left-subspace monotonicity $\|\bfU_i\bfU_i^T\bfM - \bfM\|_F \le \|\bfU_{i-1}\bfU_{i-1}^T\bfM - \bfM\|_F$ holds unconditionally (`thm_subspace_left_le`, `thm_subspace_left_lt_iff`).

## Source & Attribution

- **Title**: *Splitting numerical integration for matrix completion*
- **Author(s)**: Qianqian Song
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2202.06482 (`arXiv:2202.06482v1`); arXiv cs.LG (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all mathematical definitions, constructions, algorithms, and theorems in Sections 2 and 3 of `main.tex` (`arXiv:2202.06482v1`), covering fixed-rank matrix manifold geometry, the Koch–Lubich Riemannian gradient projection (Proposition 1), Galerkin tangent projection and three-term sub-ODE splitting (Theorem 1), the OBA splitting numerical integration algorithm (Algorithm 1), full-observation Frobenius and subspace convergence (Theorems 2 and 3), and low-rank matrix completion convergence (Theorem 4). Section 4 (`Empirical Evaluation`) reports experimental benchmarks on synthetic and recommendation-system datasets and contains no mathematical statements.
- **Statement discrepancies**: Three minor statement/pseudocode discrepancies in `arXiv:2202.06482v1` (descent gradient sign in Algorithm 1 Step 2, non-stationarity guard for strict inequalities in Theorems 2–4, and the `i = 1` vs. `i ≥ 2` index bound for left-subspace monotonicity in Theorem 3) are documented with compiling counterexamples and sharp amended theorems in `## Formalization Notes`.

## Module Map

- [Papers/arxiv_2202_06482.lean](Papers/arxiv_2202_06482/): Root umbrella module exporting the formalization.
- [Manifold.lean](Papers/arxiv_2202_06482/Manifold.lean): Column-orthonormal matrices, orthogonal projectors `P_U` and `P_U^⊥`, rank-`r` factorizations `Y = U S Vᵀ` with orthogonal gauge invariance, Stiefel and rank-`r` tangent spaces, unique gauge-fixed tangent coordinates, and Koch–Lubich Riemannian gradient projection (`prop_koch_lubich_tangent_proj`, `prop_koch_lubich_optimality`).
- [SplittingODE.lean](Papers/arxiv_2202_06482/SplittingODE.lean): Equivalence between the Galerkin condition and the tangent projector `P̃_Y`, three-term sub-generator splitting `L = L_A + L_B + L_O`, matrix derivative rules, and analytical characterization of the three sub-ODEs (`thm_subODE_A`, `thm_subODE_B`, `thm_subODE_O`, `thm_subODE`).
- [Algorithm.lean](Papers/arxiv_2202_06482/Algorithm.lean): General QR-based splitting numerical integration step (`IsSNIStep`, `IsSNISequence`), exact algebraic telescoping identities (`K = M V`, `S_{i-1+2/3} = U_iᵀ U_{i-1} S_{i-1}`, `L = Mᵀ U_i`, `Y_i = P_{U_i} M`), explicit Householder QR realization (`sniStep`, `sniIter`), and final SVD post-processing (`exists_svd_reorthogonalization`).
- [Convergence.lean](Papers/arxiv_2202_06482/Convergence.lean): Frobenius-norm Pythagorean projection identities, exact one-step error decomposition (`sniStep_frobenius_error_identity`), full-observation monotonic error decrease and strict-decrease characterization (`thm_fullobservation_le`, `thm_fullobservation_lt_iff`), and left/right subspace convergence (`thm_subspace_left_step_one`, `thm_subspace_right_le`, `thm_subspace_right_lt_iff`, `thm_subspace_left_le`, `thm_subspace_left_lt_iff`).
- [MatrixCompletion.lean](Papers/arxiv_2202_06482/MatrixCompletion.lean): Orthogonal entrywise observation mask projectors (`obsProj`, `obsProjCompl`), matrix completion objective `f_1(Y) = (1/2) ‖P_Ω(M) - P_Ω(Y)‖_F^2`, reduction to full-observation splitting on `P_Ω(M) + P_{Ω^c}(Y)`, monotonic convergence and strict-decrease characterization (`thm_convergence_le`, `thm_convergence_lt_iff`), and compiling counterexamples (`counterexample_positive_grad_sign`, `counterexample_stationary_point`, `counterexample_subspace_left_step_one`).
