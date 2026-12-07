# Formalization of *The infinity norm bounds and characteristic polynomial for high order RK matrices* (`arXiv:2203.04086v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A complete Lean 4 formalization of Gayatri Čaklović, *The infinity norm bounds and characteristic polynomial for high order RK matrices* (`arXiv:2203.04086v1`). All theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Notes on minor typographical and notational discrepancies in `main.tex` (`arXiv:2203.04086v1`) resolved during formalization.

1. **Lower bound in intermediate integral inequality (Section 2.1, line 148)**
   - **Source text**: For $p \in P_{m-1}$ normalized by $\max_{1 \le i \le M} |p(t_i)| = 1$, line 148 writes
     $$t_i \le \left|\int_0^{t_i} p(s)\,ds\right| \le \sqrt{t_i}.$$
   - **Clarification**: The lower bound $t_i \le |\int_0^{t_i} p(s)\,ds|$ holds for the constant polynomial $p \equiv 1$ (used earlier in lines 107–113 to obtain $t_m \le \|\mathbf{A}\|_\infty$), whereas an arbitrary normalized polynomial $p \in P_{m-1}$ can have smaller integral (for example, when $m = 2$, $t = (0, 1)$, and $p(s) = 1 - 2s$, we have $\max_i |p(t_i)| = 1$ while $|\int_0^1 p(s)\,ds| = 0 < 1 = t_2$). Only the upper bound $|\int_0^{t_i} p(s)\,ds| \le \sqrt{t_i}$ is needed to deduce $\|\mathbf{A}\|_\infty \le \sqrt{t_m} \le 1$.
   - **Formalization**: `abs_integral_poly_le_sqrt_node_of_isExactOfDegree` (`NormBounds.lean`) formalizes the upper bound $|\int_0^{t_i} p(s)\,ds| \le \sqrt{t_i}$, and `linfty_opNorm_collocationMatrix_bounds_of_isExactOfDegree` combines it with `sup'_nodes_le_linfty_opNorm_collocationMatrix` (`CollocationNorm.lean`) to prove $t_m \le \|\mathbf{A}\|_\infty \le \sqrt{t_m} \le 1$.

2. **Polynomial variable name in eq. (13) (Section 3, line 197)**
   - **Source text**: Equation (13) writes
     $$p_A(\lambda) = m!t^m + (m-1)!a_{m-1}t^{m-1} + \dots + a_0,$$
     using $t$ instead of $\lambda$ on the right-hand side.
   - **Formalization**: `rkCharpoly` (`Charpoly.lean`) defines $p_A(X) = \sum_{k=0}^m k!\,a_k X^k \in \mathbb{R}[X]$ in the polynomial indeterminate `Polynomial.X`.

3. **Diagonal factor in Vandermonde identity and nonsingularity hypothesis (Section 3, lines 196–198 & 243)**
   - **Source text**: Line 243 writes $\mathbf{A}\mathbf{V} = \mathbf{D}_m\mathbf{V}$ with $\mathbf{D}_m = \mathrm{diag}(1, 1/2, \dots, 1/m)$ on the left, and concludes that $\mathbf{A}$ is nonsingular whenever the quadrature rule integrates polynomials of degree $m - 1$ exactly and the nodes are distinct.
   - **Clarification**: Since $(\mathbf{A}\mathbf{V})_{i,k} = \int_0^{t_i} s^k\,ds = t_i^{k+1}/(k+1)$, the left diagonal factor $\mathrm{diag}(t_1, \dots, t_m)$ is omitted in line 243; the exact identity is
     $$\mathbf{A}\mathbf{V} = \mathrm{diag}(t_1, \dots, t_m)\,\mathbf{V}\,\mathbf{D}_m.$$
     Consequently, $\det(\mathbf{A}) = (\prod_{i=1}^m t_i)/m!$, so $\mathbf{A}$ is nonsingular if and only if $t_1, \dots, t_m$ are pairwise distinct and $t_i \neq 0$ for every $i$. When $0 \in \{t_1, \dots, t_m\}$ (for instance, for left Gauss–Radau or Gauss–Lobatto rules on $[0, 1]$, which are exact of degree $2m - 2$ and $2m - 3$ respectively), the first row of $\mathbf{A}$ is zero and $\mathbf{A}$ is singular, while $m!\,\mathrm{charpoly}(\mathbf{A}) = p_A$ still holds unconditionally for all pairwise distinct nodes.
   - **Formalization**: `collocationMatrix_mul_vandermonde_eq_diagonal`, `det_collocationMatrix`, and `isUnit_det_collocationMatrix_iff` (`Charpoly.lean`) establish the exact Vandermonde identity, determinant formula, and nonsingularity equivalence, and `factorial_mul_charpoly_collocationMatrix` proves $m!\,\mathrm{charpoly}(\mathbf{A}) = p_A$ for all pairwise distinct nodes $t_1, \dots, t_m \in \mathbb{R}$.

## Source & Attribution

- **Title**: *The infinity norm bounds and characteristic polynomial for high order RK matrices*
- **Author(s)**: Gayatri Čaklović
- **Copyright**: Copyright © 2022 Gayatri Čaklović (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.04086 (`arXiv:2203.04086v1`); arXiv math.NA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview of Formalized Results

1. **Collocation Matrices, Radau Quadrature, and Operator Norm Reformulation (`Papers/arxiv_2203_04086/CollocationNorm.lean`)**
   - `unitIntervalInner` and Cauchy–Schwarz inequalities `sq_integral_mul_le_integral_sq_mul` and `sq_abs_integral_poly_le_mul_unitIntervalInner` on $[0, 1]$.
   - Shifted left and flipped Legendre–Gauss–Radau unit quadrature rules `lgrUnitRule` and `flgrUnitRule` with degree-$2M$ polynomial exactness (`isExactOfDegree_lgrUnitRule`, `isExactOfDegree_flgrUnitRule`).
   - Collocation Runge–Kutta matrix `collocationMatrix t`, agreement with `(ButcherTableau.collocation t).matrix` (`collocation_matrix_eq`), and the Lagrange interpolation linear equivalence `nodalPolyEquiv : (Fin m → ℝ) ≃ₗ[ℝ] Polynomial.degreeLT ℝ m`.
   - Operator $\ell^\infty$-norm lower bounds (`abs_node_le_linfty_opNorm_collocationMatrix`, `sup'_nodes_le_linfty_opNorm_collocationMatrix`, `last_node_le_linfty_opNorm_collocationMatrix`) and polynomial supremum-norm characterization (`linfty_opNorm_collocationMatrix_le_iff_degreeLT`).

2. **Gauss–Lobatto Quadrature Remainder and $L^2([0, 1])$ Bound (`Papers/arxiv_2203_04086/LobattoRemainder.lean`)**
   - Smooth $C^{2M}([0, 1])$ Gauss–Lobatto remainder formula `hasLobattoRemainder_gaussLobattoUnitRule` ($M \ge 1$, i.e., $m = M + 1 \ge 2$ stages) with strictly positive Peano/Hermite error constant `gaussLobattoErrorConst` (`gaussLobattoErrorConst_pos`).
   - Leading-term splitting identity `lobatto_integral_sq_eq_sum_add_integral` and $L^2([0, 1])$ bound `integral_sq_le_one_of_gaussLobattoUnitNodes`: $\int_0^1 p(s)^2\,ds \le 1$ for every polynomial $p$ of degree at most $M$ with $|p(t_i)| \le 1$ at all $M + 1$ Gauss–Lobatto nodes.

3. **Infinity-Norm Bounds for High-Order RK Matrices (`Papers/arxiv_2203_04086/NormBounds.lean`)**
   - **Exact degree-$(2m - 2)$ quadrature rules** (`linfty_opNorm_collocationMatrix_bounds_of_isExactOfDegree`, `linfty_opNorm_collocationMatrix_bounds_of_isExactOfDegree_monotone`):
     $$t_m \le \|\mathbf{A}\|_\infty \le \sqrt{t_m} \le 1$$
     for any $m$-stage quadrature rule on $[0, 1]$ with distinct nodes, positive weights, and exactness degree at least $2m - 2$, specialized to Legendre–Gauss (`linfty_opNorm_collocationMatrix_gaussLegendre_bounds`), left Legendre–Gauss–Radau (`linfty_opNorm_collocationMatrix_lgr_bounds`), and flipped Legendre–Gauss–Radau (`linfty_opNorm_collocationMatrix_flgr_bounds`, `linfty_opNorm_collocationMatrix_flgr_eq_one`).
   - **Gauss–Lobatto quadrature rules** (`linfty_opNorm_collocationMatrix_bounds_of_hasLobattoRemainder`, `linfty_opNorm_collocationMatrix_gaussLobatto_bounds`, `linfty_opNorm_collocationMatrix_gaussLobatto_eq_one`): for $m \ge 2$ stages, $t_m \le \|\mathbf{A}\|_\infty \le \sqrt{t_m} \le 1$ (and $\|\mathbf{A}\|_\infty = 1$ on $[0, 1]$), even though Gauss–Lobatto is not exact at degree $2m - 2$ (`not_isExactOfDegree_two_mul_gaussLobattoUnitRule`).

4. **Characteristic Polynomial and Vandermonde Structure (`Papers/arxiv_2203_04086/Charpoly.lean`)**
   - Factorial-scaled characteristic polynomial identity (`factorial_mul_charpoly_collocationMatrix`): for any $m \ge 0$ and pairwise distinct nodes $t_1, \dots, t_m \in \mathbb{R}$ with nodal polynomial $\omega(X) = \prod_{i=1}^m (X - t_i) = \sum_{k=0}^m a_k X^k$,
     $$m! \cdot \mathrm{charpoly}(\mathbf{A}) = \sum_{k=0}^m k!\,a_k X^k.$$
   - Differential-equation eigenpolynomial characterization $g - \lambda g' = \omega$ (`poly_sub_smul_derivative_eq_nodalPoly`, `rkCharpoly_eval_eq_zero_of_monic_eigenpoly`).
   - Vandermonde similarity (`collocationMatrix_mul_vandermonde`), diagonal factorization $\mathbf{A}\mathbf{V} = \mathrm{diag}(t_1, \dots, t_m)\mathbf{V}\mathrm{diag}(1, 1/2, \dots, 1/m)$ (`collocationMatrix_mul_vandermonde_eq_diagonal`), determinant formula $\det(\mathbf{A}) = (\prod_{i=1}^m t_i) / m!$ (`det_collocationMatrix`), and nonsingularity criterion (`isUnit_det_collocationMatrix_iff`).

## Scope

- Umbrella target: `Papers.arxiv_2203_04086` (`Papers/arxiv_2203_04086.lean`).
- All declarations lie in `namespace Papers.arxiv_2203_04086` and depend exclusively on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Minor typographical discrepancies in `main.tex` (`arXiv:2203.04086v1`) are documented in `## Formalization Notes`.
