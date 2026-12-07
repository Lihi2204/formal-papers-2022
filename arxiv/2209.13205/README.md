# Adaptive Approximation of Nonlinear Eigenproblems by Minimal Rational Interpolation

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Davide Pradovera, *Adaptive approximation of nonlinear eigenproblems by
minimal rational interpolation*, Proc. Appl. Math. Mech. 22(1) (2023), `arXiv:2209.13205v2`.

## Formalization Notes

Formalization notes for Davide Pradovera, *Adaptive approximation of nonlinear eigenproblems by
minimal rational interpolation*, Proc. Appl. Math. Mech. 22(1) (2023), `arXiv:2209.13205v2`.

### 1. Keldysh Resolvent Expansion (Section 2.3, Theorem 1, Equation (8))

- **Compiled statement**: For an analytic matrix-valued function $T: \mathbb{C} \to
  \mathbb{C}^{n \times n}$, an eigenvalue $\lambda \in \mathbb{C}$, and any vector $v \in
  \mathbb{C}^n$, Theorem 1 (Equation (8)) asserts the existence of $N > 0$,
  vectors $\{v_k\}_{k=1}^N \subset \mathbb{C}^n \setminus \{0\}$, coefficients
  $\{\alpha_k\}_{k=1}^N \subset \mathbb{C}$, a neighborhood $Z$ of $\lambda$, and an analytic
  function $s : Z \to \mathbb{C}^n$ such that
  $T(z)^{-1} v = s(z) + \sum_{k=1}^N \alpha_k v_k (z - \lambda)^{-k}$ on $Z \setminus \{\lambda\}$
  and *all* vectors $\{v_k\}_{k=1}^N$ solve $T(\lambda) v_k = 0$.
- **Note**:
  1. Punctured invertibility of $T(z)$ near $\lambda$ is omitted: for the identically zero
     $1 \times 1$ entire pencil $T(z) \equiv 0$, $\lambda = 0$ is an eigenvalue yet $T(z)$ is
     singular for every $z \in \mathbb{C}$ (proved in
     `Papers.arxiv_2209_13205.NonlinearEigenproblem.not_punctured_invertible_zero_pencil`).
  2. Even when $T(z)$ is invertible on $\mathbb{C} \setminus \{\lambda\}$, if the resolvent has a
     pole of order $N > 1$, lower-order principal-part coefficients need not be eigenvectors of
     $T(\lambda)$ (they are generalized eigenvectors in a Jordan/Keldysh chain). For the entire
     $2 \times 2$ Jordan pencil $T(z) = z I_2 - J_2(0)$ at $\lambda = 0$ with $v = e_2$, we have
     $T(z)^{-1} e_2 = z^{-2} e_1 + z^{-1} e_2$, whose first-order coefficient $e_2 \notin \ker T(0)$
     (proved in
     `Papers.arxiv_2209_13205.NonlinearEigenproblem.not_keldysh_all_eigenvectors_jordanBlock_two`).
- **Formalization**: Under standard Lean axioms, we prove three sharp versions:
  - `keldysh_resolvent_simple_det`: when $\mathrm{ord}_\lambda(\det T) = 1$, $T(z)$ is invertible on
    a punctured neighborhood of $\lambda$ and the expansion holds with genuine eigenvectors of
    $T(\lambda)$.
  - `keldysh_resolvent_bounded_first_order`: when $\det T(z)$ does not vanish identically near
    $\lambda$ and $(z - \lambda) T(z)^{-1}$ is bounded on a punctured neighborhood of $\lambda$
    (semisimple pole), the expansion holds with genuine eigenvectors of $T(\lambda)$.
  - `keldysh_resolvent_isolated_eigenvalue`: for any isolated eigenvalue ($\det T(z)$ not
    identically zero near $\lambda$), the local Laurent principal part exists and every
    highest-order nonzero coefficient vector is a genuine eigenvector of $T(\lambda)$.

### 2. Arrowhead Companion Pencil Poles and Laurent Order (Section 2.1, Equations (4)–(5))

- **Compiled statement**: Equation (4) states that for any finite
  $\lambda \in \mathbb{C}$, $\lim_{z \to \lambda} \|\widetilde{u}(z)\| = \infty \iff \exists v \neq 0$
  such that $E(z, q) v = \lambda B v$, where $(E(z, q), B)$ is the $(S + 1) \times (S + 1)$
  arrowhead companion pencil. Immediately afterward (Equation (5)), the text
  identifies a pole of $\widetilde{u}$ of order $N > 0$ with an eigenvalue of (4) of
  multiplicity $N$.
- **Note**: The characteristic determinant satisfies
  $\det(E(z, q) - \lambda B) = (-1)^S D_{\mathrm{cl}}(\lambda)$, so finite eigenvalues of
  $(E(z, q), B)$ coincide with zeros of the cleared denominator $D_{\mathrm{cl}}(\lambda)$ (which
  by `RatFunc.exists_barycentricPencil_eigenvector_iff` matches (4)). When the barycentric
  numerator $N_{\mathrm{cl}}(\lambda)$ vanishes simultaneously with $D_{\mathrm{cl}}(\lambda)$ (a
  Froissart doublet), $(E(z, q), B)$ has a finite eigenvalue at $\lambda$ even though
  $\widetilde{u}(z)$ has a removable singularity (or strictly lower pole order than the algebraic
  multiplicity $N$) and remains bounded as $z \to \lambda$ (proved on a concrete $2 \times 2$
  diagonal resolvent in
  `Papers.arxiv_2209_13205.AdaptiveInterpolation.froissart_doublet_resolvent_witness` and
  `NumericalAnalysis.froissart_doublet_cancellation_witness`).
- **Formalization**:
  - Assuming $\lambda \notin \{z_1, \dots, z_S\}$ and non-vanishing numerator $n(\lambda) \neq 0$,
    `NumericalAnalysis.tendsto_norm_barycentricRationalInterp_atTop_iff` proves the exact
    equivalence $\lim_{z \to \lambda} \|\widetilde{u}(z)\| = \infty \iff \exists v \neq 0,\, (E(z, q) -
    \lambda B) v = 0$.
  - `NumericalAnalysis.exists_laurent_barycentricRationalInterp` and
    `AdaptiveInterpolation.exists_laurent_resolventInterp` establish the full order-$N$ Laurent
    expansion (5) at any root $\lambda$ of $D_{\mathrm{cl}}$ of multiplicity
    $N > 0$ together with the sharp characterization $\mathbf{r}_N \neq 0 \iff N_{\mathrm{cl}}(\lambda)
    \neq 0$.
  - `NumericalAnalysis.barycentricRationalNum_ne_zero_of_linearIndependent`,
    `NumericalAnalysis.barycentricClearedNum_ne_zero_of_linearIndependent`, and
    `AdaptiveInterpolation.exists_laurent_resolventInterp_of_linearIndependent` prove that
    $n(\lambda) \neq 0$ and $\mathbf{r}_N \neq 0$ hold automatically whenever
    $\lambda \notin \{z_1, \dots, z_S\}$, $q \neq 0$, and the snapshots $\{u(z_1), \dots, u(z_S)\}$
    are linearly independent.

### 3. Reference-Domain Pullback Helmholtz PDE (Section 3, Equation (10))

- **Compiled statement**: Under the domain mapping $\phi_z : \Omega^\star \to \Omega(z)$ and
  $\widehat{w}((\widehat{x}, \widehat{y}), z) := w(\phi_z(\widehat{x}, \widehat{y}), z)$,
  Equation (10) writes
  $$\left(-(a_1 \partial_{\widehat{x}} + a_2 \partial_{\widehat{x}})^2 + (a_3 \partial_{\widehat{x}} + a_4 \partial_{\widehat{x}})^2 - k^2\right) \widehat{w}((\widehat{x}, \widehat{y}), z) = 0.$$
- **Note**: Every partial derivative in (10) is printed as $\partial_{\widehat{x}}$ (omitting
  $\partial_{\widehat{y}}$ in the second term of each differential operator), and the second
  squared operator carries a $+$ sign instead of $-$. At $z = 2 \in [1, 3]$ (where $\phi_2 =
  \mathrm{id}$, $a_1 = a_4 = 1$, and $a_2 = a_3 = 0$) and $k = 10$, the literal operator reduces
  to $-100 \widehat{w}$, rejecting every nonzero field $\widehat{w}$, whereas plane waves such as
  $w(x, y) = \cos(10(x + 1/4))$ satisfy both the interior Helmholtz equation
  $(-\partial_{xx} - \partial_{yy} - 10^2)w = 0$ and the inlet Neumann condition $-\partial_x w = 0$
  on $\Gamma_{\text{inlet}}^\star$ (proved in
  `Papers.arxiv_2209_13205.HelmholtzResonator.not_literalRefHelmholtzOp_equiv_at_two`).
- **Formalization**: Defining $D_1 = a_1 \partial_{\widehat{x}} + a_2 \partial_{\widehat{y}}$ and
  $D_2 = a_3 \partial_{\widehat{x}} + a_4 \partial_{\widehat{y}}$ from $\begin{bmatrix} a_1 & a_2 \\
  a_3 & a_4 \end{bmatrix} = (J\phi_z)^{-\top}$, `repairedRefHelmholtzOp_comp_neckMap` and
  `satisfiesRepairedRefHelmholtz_comp_neckMap_iff` prove that
  $(-D_1^2 - D_2^2 - k^2) \widehat{w} = 0$ together with $-\partial_{\widehat{x}} \widehat{w} = 0$
  on $\Gamma_{\text{inlet}}^\star$ and $\widehat{w} = 0$ on $\partial\Omega^\star \setminus
  \Gamma_{\text{inlet}}^\star$ is equivalent to the physical Helmholtz boundary value problem
  Equation (9) on $\Omega(z)$ for all $z > 0$ and all $C^2$ fields $w$.

## Source & Attribution

- **Title**: *Adaptive approximation of nonlinear eigenproblems by minimal rational interpolation*
- **Author(s)**: Davide Pradovera
- **Copyright**: Copyright © 2022 Davide Pradovera (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.13205v2 (`arXiv:2209.13205v2`); DOI: https://doi.org/10.1002/pamm.202200032; Proc. Appl. Math. Mech. (2023), 22(1)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in this formalization and its supporting library module
`PaperLib.NumericalAnalysis.Approximation.MinimalRationalInterp` are proved under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

- **Formalized mathematical content**:
  - Section 1 (Equation (1)): nonlinear eigenproblems $T(\lambda) w_\lambda = 0$, non-homogeneous vector
    and tall-skinny block matrix resolvents $u(z) = T(z)^{-1} v$ and $U(z) = T(z)^{-1} V$, and
    eigenvector-nonlinear problems $T(\lambda, w_\lambda) w_\lambda = 0$, $T(z, u(z)) u(z) = v$.
  - Sections 2 and 2.1 (Equations (2)–(6), Footnotes 1–2): vector-valued barycentric rational
    interpolation in Banach and Hilbert spaces built atop
    `PaperLib.NumericalAnalysis.Barycentric.Basic`,
    `PaperLib.NumericalAnalysis.Barycentric.Calculus`, and
    `PaperLib.NumericalAnalysis.Approximation.BarycentricRational`, exact nodal interpolation,
    limit at infinity, arrowhead companion pencil eigenvalue count bound $\le S - 1$, general
    order-$N$ Laurent principal-part expansion with highest-order residue criterion, simple-pole
    residue limit, Gramian and Rayleigh-quotient minimal rational interpolation (for Euclidean
    vectors and Frobenius block resolvents), and unit-norm MRI eigenvector existence and optimality.
  - Section 2.2 (Equation (7), Remark 1, Figure 1): extended-real (`ℝ≥0∞`) greedy residual
    indicator $\rho(x) = \|\omega(x)\|_e / \|D_{\mathrm{cl}}(x)\|_e$ matching $|d(x)|^{-1}$ off
    nodes and poles, $\top$ at surrogate poles, and $0$ at sample nodes; exact linear-pencil
    residual norm identity and argmax equivalence; greedy sampling step; Remark 1 snapshot-dependence
    analysis; and unique global maximization over the full closed interval $[-1, 1]$ for both
    analytical cases of Figure 1 ($1/2$ in the left panel, $-2 + \sqrt{3}$ in the right panel).
  - Section 2.3 (Theorem 1, Equation (8)): compiling disproofs of the literal Keldysh
    statement, sharp repaired Keldysh theorems for simple, semisimple, and isolated eigenvalues,
    and the collinear $\sin(\lambda) I_n$ rank-1 degeneracy.
  - Section 3 and Appendix A (Equations (9)–(10)): Helmholtz resonator reference
    domain $\Omega^\star$ with open Euclidean unit-disk cutouts (closed and compact, including
    curved circular-arc walls on $\partial\Omega^\star \setminus \Gamma_{\text{inlet}}^\star$),
    global $C^1$-diffeomorphism $\phi_z$, explicit `fderiv` identification with $J\phi_z$ and
    inverse-transpose coefficients $a_1, \dots, a_4$, disproof of the literal pullback PDE at
    $z = 2, k = 10$, and sharp repaired chain-rule pullback PDE equivalence.
  - See [Formalization Notes](#formalization-notes) for statement discrepancies identified and repaired
    during formalization.
- **Computational simulation boundary**: The FEniCS finite-element discretization ($n = 52344$)
  and empirical numerical convergence plots reported in Section 3 (Figures 2–5) are numerical
  experiments rather than mathematical theorems and are not re-simulated in Lean.

## Module Map

- `Papers/arxiv_2209_13205.lean`: root module re-exporting the paper formalization.
- `Papers/arxiv_2209_13205/Keldysh.lean`: Section 1 eigenproblem/resolvent formulations and
  Section 2.3 Keldysh theory.
- `Papers/arxiv_2209_13205/AdaptiveInterpolation.lean`: Section 2, 2.1, and 2.2 minimal rational
  interpolation, Laurent principal-part expansion, arrowhead companion pencil, greedy residual
  indicator, and Figure 1 / Remark 1 results.
- `Papers/arxiv_2209_13205/HelmholtzResonator.lean`: Section 3 and Appendix A parametric resonator
  geometry, mapping, Jacobian, and pullback Helmholtz PDE.
- `PaperLib/NumericalAnalysis/Approximation/MinimalRationalInterp.lean`: general Hilbert- and
  Banach-space barycentric rational and minimal rational interpolation library module.
