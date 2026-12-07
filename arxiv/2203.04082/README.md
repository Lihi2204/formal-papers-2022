# Formalization of `arXiv:2203.04082v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Bartłomiej Zawalski, *"A concise formula for the Hessian determinant of a function parameterising a quadratic hypersurface"* (`arXiv:2203.04082v1`).

## Formalization Notes

The notes below record a minor boundary condition identified during the formalization of Bartłomiej Zawalski, *"A concise formula for the Hessian determinant of a function parameterising a quadratic hypersurface"* (`paper.tex`, `arXiv:2203.04082v1`).

### 1. Non-degeneracy condition in Remark 1 when $\Delta_y \equiv 0$

- **Source location**: `paper.tex`, lines 203–205 (Remark 1, `arXiv:2203.04082v1`).
- **Source statement**: Remark 1 observes that if $|\mathbf{H}_y(\mathbf{x}_0)| = 0$ or $\Delta_y(\mathbf{x}_0) = 0$ at some $\mathbf{x}_0 \in \Omega$, then $|\mathbf{Q} + \mathbf{Q}^\top| = 0$ and consequently $|\mathbf{H}_y(\mathbf{x})| = 0$ for all $\mathbf{x} \in \Omega$, adding: *"Note that if $\Delta_y$ vanishes identically then $\mathbf{Q}$ has rank one, which means that the hypersurface is just a hyperplane and thus $y$ is an affine function, which also yields $|\mathbf{H}_y| = 0$."*
- **Issue**: When $\mathbf{Q} + \mathbf{Q}^\top = \mathbf{0}$ (for example $\mathbf{Q} = \mathbf{0}$, which has rank $0$ rather than rank $1$), the quadratic equation $\mathbf{v}(\mathbf{x})^\top \mathbf{Q} \mathbf{v}(\mathbf{x}) = 0$ and $\Delta_y(\mathbf{x}) \equiv 0$ hold identically on $\Omega$ for *every* $C^2$ function $y : \Omega \to \mathbb{R}$, without forcing $y$ to be affine or $|\mathbf{H}_y| = 0$.
- **Counterexample**: Take $n = 1$, $\mathbf{Q} = \mathbf{0} \in M_3(\mathbb{R})$, $\Omega = \mathbb{R}$, and $y(x_0) = \sin(x_0)$. Then $\mathbf{v}(x_0)^\top \mathbf{Q} \mathbf{v}(x_0) = 0$ and $\Delta_y(x_0) = 0$ everywhere on $\mathbb{R}$, whereas $\det \mathbf{H}_y(\pi/2) = -\sin(\pi/2) = -1 \neq 0$. This counterexample is formalized in `Papers.arxiv_2203_04082.exists_zero_discriminant_nonzero_hessian_det` ([`Remarks.lean`](Papers/arxiv_2203_04082/Remarks.lean)).
- **Formalization**:
  - `Papers.arxiv_2203_04082.det_add_transpose_eq_zero_of_det_hessian_or_disc_eq_zero` proves unconditionally that $|\mathbf{H}_y(\mathbf{x}_0)| = 0$ or $\Delta_y(\mathbf{x}_0) = 0$ at some $\mathbf{x}_0 \in \Omega$ implies $\det(\mathbf{Q} + \mathbf{Q}^\top) = 0$.
  - `Papers.arxiv_2203_04082.det_hessianMatrix_eq_zero_of_exists_eq_zero_of_disc_ne_zero` proves $\det \mathbf{H}_y(\mathbf{x}) = 0$ for all $\mathbf{x} \in \Omega$ under the explicit non-degeneracy hypothesis $\exists \mathbf{x}_1 \in \Omega,\, \Delta_y(\mathbf{x}_1) \neq 0$.

## Source & Attribution

- **Title**: *A concise formula for the Hessian determinant of a function parameterising a quadratic hypersurface*
- **Author(s)**: Bartłomiej Zawalski
- **Copyright**: Copyright © 2022 Bartłomiej Zawalski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.04082 (`arXiv:2203.04082v1`); arXiv math.GM (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

For any $C^2$ function $y : \Omega \to \mathbb{R}$ defined on an open subset $\Omega \subseteq \mathbb{R}^n$ that parameterises a quadratic hypersurface

$$\mathbf{v}(\mathbf{x})^\top \mathbf{Q} \mathbf{v}(\mathbf{x}) = 0, \qquad \mathbf{v}(\mathbf{x}) = \begin{bmatrix} \mathbf{x} \\ y(\mathbf{x}) \\ 1 \end{bmatrix},$$

Zawalski proves the closed-form identity (`\thlabel{thm:01}`, ):

$$\det(\mp \mathbf{H}_y(\mathbf{x})) \cdot \Delta_y(\mathbf{x})^{n/2 + 1} = -\det(\mathbf{Q} + \mathbf{Q}^\top),$$

where $\mathbf{H}_y(\mathbf{x})$ is the $n \times n$ Hessian matrix of $y$, $\Delta_y(\mathbf{x})$ is the quadratic discriminant with respect to $y$, and the sign $\mp$ is opposite to the square-root branch sign in $2 d y(\mathbf{x}) + 2(\mathbf{b}^\top \mathbf{x} + e) = \pm \sqrt{\Delta_y(\mathbf{x})}$.

All definitions, lemmas, main theorems, remarks, and concrete witnesses are proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2203_04082`.

## Module Structure & Main Declarations

1. [`Papers/arxiv_2203_04082/Defs.lean`](Papers/arxiv_2203_04082/Defs.lean):
   - `augmentedVec`, `hessianMatrix`: augmented vector $\mathbf{v}(\mathbf{x}) \in K^{n+2}$ and Hessian matrix $\mathbf{H}_y(\mathbf{x}) \in M_n(K)$.
   - `symPartA`, `symPartB`, `symPartC`, `symPartD`, `symPartE`, `symPartF`, `quadCoeffB`, `quadCoeffC`, `dotProduct_augmentedVec_mulVec_eq`: symmetric block decomposition of $\frac{1}{2}(\mathbf{Q} + \mathbf{Q}^\top)$ and the quadratic identity $\mathbf{v}(\mathbf{x})^\top \mathbf{Q} \mathbf{v}(\mathbf{x}) = d y(\mathbf{x})^2 + B(\mathbf{x}) y(\mathbf{x}) + C(\mathbf{x})$.
   - `quadDiscriminant`, `hypersurfaceDiscriminant`, `discLambda`, `discMu`, `discNu`, `hypersurfaceDiscriminant_eq_quad`: discriminant $\Delta_y(\mathbf{x}) = B(\mathbf{x})^2 - 4 d C(\mathbf{x}) = -4 \mathbf{x}^\top \mathbf{\Lambda} \mathbf{x} + 8 \boldsymbol{\mu}^\top \mathbf{x} - 4 \nu$.
   - `quadBranchDeriv`, `quadBranchDeriv_sq_eq_hypersurfaceDiscriminant`, `branchOppSign`, `branchOppSign_mul_quadBranchDeriv`: branch derivative $w(\mathbf{x}) = 2 d y(\mathbf{x}) + 2(\mathbf{b}^\top \mathbf{x} + e)$ satisfying $w(\mathbf{x})^2 = \Delta_y(\mathbf{x})$.

2. [`Papers/arxiv_2203_04082/MatrixAlgebra.lean`](Papers/arxiv_2203_04082/MatrixAlgebra.lean):
   - `harville_det_add_mul_mul` (`\thlabel{lem:01}`): Harville's determinant lemma $\det(\mathbf{R} + \mathbf{S}\mathbf{T}\mathbf{U}) = \det(\mathbf{R})\det(\mathbf{T})\det(\mathbf{T}^{-1} + \mathbf{U}\mathbf{R}^{-1}\mathbf{S})$.
   - `harville_isUnit_add_vecMulVec_iff`, `harville_inv_add_vecMulVec` (`\thlabel{lem:02}`): Sherman–Morrison invertibility and inverse formula for rank-one updates $\mathbf{R} + \mathbf{u}\mathbf{v}^\top$.
   - `det_neg_eight_smul_discLambda`, `harville_inv_discLambda`, `det_add_transpose_eq_schur`: determinant and inverse formulas for $\mathbf{\Lambda} = d\mathbf{A} - \mathbf{b}\mathbf{b}^\top$ and Schur-complement determinant of $\mathbf{Q} + \mathbf{Q}^\top$.
   - `hessianAlgebraicTerm`, `det_hessianAlgebraicTerm_eq`: $(n + 2) \times (n + 2)$ block congruence identity $w^{2n} \det(\mathbf{Q} + \mathbf{Q}^\top) = -w^2 \det(\mathbf{M}_{\mathrm{alg}})$, valid over any field $K$ of characteristic zero without invertibility assumptions on $d$ or $\mathbf{A}$.

3. [`Papers/arxiv_2203_04082/MainTheorem.lean`](Papers/arxiv_2203_04082/MainTheorem.lean):
   - `quadBranchDeriv_pow_three_smul_hessianMatrix`: second-order implicit differentiation identity $w(\mathbf{x})^3 \mathbf{H}_y(\mathbf{x}) = -\mathbf{M}_{\mathrm{alg}}(\mathbf{x})$ over any complete nontrivially normed field $K$ of characteristic zero.
   - `det_neg_hessianMatrix_mul_pow_eq`: polynomial-branch determinant formula $\det(-\mathbf{H}_y(\mathbf{x})) w(\mathbf{x})^{n+2} = -\det(\mathbf{Q} + \mathbf{Q}^\top)$ across all $\mathbf{x} \in \Omega$ (including points where $w(\mathbf{x}) = 0$ and the parabolic case $d = 0$).
   - `det_hessianMatrix_mul_discriminant_rpow`, `det_sign_smul_hessianMatrix_mul_discriminant_rpow`: Zawalski's Main Theorem (`\thlabel{thm:01}`, ).
   - `unitSphere_semicircle_hessian_det_witness`, `paraboloid_zero_d_hessian_det_witness`: concrete non-vacuity checks on the unit circle ($n = 1, d = 1$) and parabola ($n = 1, d = 0$).

4. [`Papers/arxiv_2203_04082/Remarks.lean`](Papers/arxiv_2203_04082/Remarks.lean):
   - `det_add_transpose_eq_zero_of_det_hessian_or_disc_eq_zero`, `det_hessianMatrix_eq_zero_of_exists_eq_zero_of_disc_ne_zero`, `exists_zero_discriminant_nonzero_hessian_det`: Remark 1 on the vanishing locus of $\det \mathbf{H}_y$ and $\Delta_y$, together with a counterexample when $\Delta_y \equiv 0$.
   - `det_neg_hessianMatrix_eq_of_even`, `det_branch_hessianMatrix_eq_of_even`: Remark 2 on branch-sign independence when $n$ is even.
   - `complex_det_hessianMatrix_mul_branch_pow`: Remark 3 on the complex holomorphic analogue over $\Omega \subseteq \mathbb{C}^n$.
