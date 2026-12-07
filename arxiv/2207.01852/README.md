# Confluent Vandermonde with Arnoldi (`arXiv:2207.01852v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (under standard Lean axioms) of Qiang Niu, Hui Zhang, and Youzhou Zhou,
*Confluent Vandermonde with Arnoldi* (`arXiv:2207.01852v1`, 2022-07-05).

## Source & Attribution

- **Title**: *Confluent Vandermonde with Arnoldi*
- **Author(s)**: Qiang Niu, Hui Zhang, Youzhou Zhou
- **Copyright**: Copyright © 2022 Qiang Niu, Hui Zhang, Youzhou Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.01852 (`arXiv:2207.01852v1`); arXiv math.NA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all analytical, algebraic, numerical-linear-algebraic, and boundary
value problem formulations in `vand.tex` (`arXiv:2207.01852v1`,
Sections 1–9), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Confluent Vandermonde & Krylov Structure (Section 1, Theorem 1; Section 9)**:
  Exact falling-factorial formulas for higher-order derivative blocks $V_{(r)}$ and stacked
  confluent Vandermonde matrices $[V; V_{(1)}; \dots; V_{(\ell)}]$, the nilpotent-bidiagonal
  confluent Krylov operator $M_\ell(X)$, the Krylov column representation
  $M_\ell(X)^k [\mathbf{e}; \mathbf{0}; \dots; \mathbf{0}]$, Krylov subspace identification,
  full column rank under distinct-node multiplicity bounds, the $\sqrt{m}$-scaled confluent
  Arnoldi relation $M_\ell(X) Q_{-} = Q H$, recursive Arnoldi basis polynomials $p_k$ and their
  derivatives (`polyfitAh` / `polyvalAh`), invertible upper-triangular change of basis between
  Arnoldi and monomial coordinates, and exact equivalence with the Brubeck–Trefethen derivative
  recursion.
- **Conditioning & Fitting/Evaluation Regimes (Sections 1–3 & 8, Examples 1, 2, 7)**:
  Spectral-norm conditioning $\kappa_2(Q) = 1$ ($Q^+ = m^{-1} Q^*$), normal-equations and
  variational least-squares equivalence across all four fitting/evaluation regimes (`polyfitAh`,
  `polyfitA`, and mixed regimes), Chebyshev–Lobatto Hermite and Lagrange interpolation recovery
  on $f(x) = 1/(1 + 25 x^2)$, two-interval equidistant least-squares fitting on $f(x) = \sqrt{|x|}$
  over $[-1, -1/3] \cup [1/5, 1]$, and `polyfitAih` polynomial indefinite integration with
  Fundamental Theorem of Calculus recovery and two-interval discretization on $\mathrm{sign}(x)$.
- **Continuous & Discrete Boundary Value Problems (Sections 4–7, Examples 3–6)**:
  Unit-circle Hermite Fourier extension on $[-2, 2]$ with unitary chain-rule scaling, planar
  harmonicity ($-\Delta u = 0$) and Dirichlet-to-Neumann normal derivative representation
  $\partial_{\boldsymbol\nu} u(z) = \mathrm{Re}(\nu(z) h'(z))$ for $u = \mathrm{Re}\,h$, the
  discrete Steklov generalized eigenvalue problem $Q_\nu \boldsymbol{\beta} = \lambda Q_{00}
  \boldsymbol{\beta}$, constructive thin-QR reduction and full-column-rank non-vacuity witness on
  the $1 : 5$ ellipse, and the mixed Neumann–Steklov cup sloshing problem on $\Omega = (0, 1)^2$
  with universal rank deficiency $\mathrm{rank}(B Q_{00}) \le n + 1 < 2n + 1$, first-kind
  Chebyshev grid verification, isometric/SVD subspace reduction, and exact analytic eigenmodes.

Numerical floating-point round-off experiments plotted in Figures 1–7 are outside the scope of
symbolic Lean formalization, while every mathematical grid, function, matrix system, conditioning
identity, and exact/variational equivalence underlying Examples 1–7 is formalized.

## Module Structure

| Source Section (`vand.tex`) | Lean Module | Main Contents |
| :--- | :--- | :--- |
| Umbrella export | `Papers/arxiv_2207_01852.lean` | Re-exports all eight modules in `Papers.arxiv_2207_01852` |
| Section 1 (Theorem 1) | `Papers/arxiv_2207_01852/ConfluentKrylov.lean` | Stacked confluent Vandermonde matrices $[V; V_{(1)}; \dots; V_{(\ell)}]$, confluent Krylov operator $M_\ell(X)$, Krylov column generation |
| Sections 1 & 9 | `Papers/arxiv_2207_01852/ConfluentArnoldi.lean` | $\sqrt{m}$-scaled confluent Arnoldi process $M_\ell(X) Q_{-} = Q H$, basis polynomials $p_k$, triangular basis conversions, Brubeck–Trefethen recursion equivalence |
| Section 1 (four regimes) | `Papers/arxiv_2207_01852/LeastSquaresRegimes.lean` | $\kappa_2(Q) = 1$, $Q^+ = m^{-1} Q^*$, normal-equations and variational least-squares equivalence across all four fitting/evaluation regimes |
| Sections 2–3 & 8 (Examples 1, 2, 7) | `Papers/arxiv_2207_01852/InterpolationFitting.lean` | Chebyshev Hermite/Lagrange interpolation on $1/(1+25x^2)$, two-interval least squares on $\sqrt{\lvert x\rvert}$, `polyfitAih` indefinite integration |
| Sections 4–6 (continuous PDEs) | `Papers/arxiv_2207_01852/HarmonicSloshing.lean` | Continuous Fourier extension series, $-\Delta(\mathrm{Re}\,h) = 0$, $\partial_{\boldsymbol\nu} u = \mathrm{Re}(\nu h')$ on star-shaped domains, continuous Steklov expansion |
| Section 7 (Example 6, continuous) | `Papers/arxiv_2207_01852/CupSloshingModes.lean` | Continuous mixed Neumann–Steklov square-cup sloshing eigenmodes (`sloshingMode`) and $\sinh$ formula counterexample |
| Sections 4–6 (Examples 3, 4, 5) | `Papers/arxiv_2207_01852/DiscreteSteklov.lean` | Unitary chain-rule scaling for Hermite Fourier extension, 500-point Chebyshev witness and unscaled counterexample, $10n$-point star-shaped DtN witness, discrete Steklov pencil, thin-QR reduction, $1 : 5$ ellipse witness |
| Section 7 (Example 6, discrete) | `Papers/arxiv_2207_01852/DiscreteSloshing.lean` | Discrete square-cup sloshing pencil, $\mathrm{rank}(B Q_{00}) \le n + 1$, Chebyshev grid verification, isometric/SVD subspace reduction, omitted-$\lambda$ counterexample |

## Formalization Notes

Three minor repairable statement discrepancies in `vand.tex`
(`arXiv:2207.01852v1`) are formalized with compiling counterexamples (under standard Lean axioms)
and repaired theorems covering all downstream claims:

1. **Chain-rule factor in discrete Hermite Fourier extension** (`vand.tex` Section 4, Example 3,
   lines 293–302, `arXiv:2207.01852v1`): With $z_j = \mathrm{e}^{\mathrm{i}\pi x_j / 2}$ and
   $f(x) \approx \mathrm{Re}\!\left(\sum_{k=0}^n z(x)^k c_k\right)$, differentiating with respect
   to $x$ yields $-\frac{2}{\pi} f'(x) \approx \mathrm{Im}\!\left(\sum_{k=0}^n k z(x)^k c_k\right)
   = \mathrm{Im}\!\left(z(x) \sum_{k=0}^n k z(x)^{k-1} c_k\right)$ (lines 282–290). However, the
   MATLAB modification in lines 293–302 forms the real system directly from the unscaled confluent
   Vandermonde matrix $A = [V; V_{'}]$ (or $Q$), whose derivative block has entries $k z_j^{k-1}$
   rather than $k z_j^k$, omitting the diagonal chain-rule factor $Z = \mathrm{diag}(z_1, \dots,
   z_m)$.
   - *Counterexample*: `Papers.arxiv_2207_01852.fourierExt_unscaled_discrepancy_counterexample`
     in `Papers/arxiv_2207_01852/DiscreteSteklov.lean` (at $n = 1$, $c = (0, 1)^\top$, $s = (1)$,
     the true scaled derivative is $1$ while the unscaled block evaluates to $0 \neq 1$).
   - *Repaired theorems*: Left-multiplying by the unitary scaling `fourierChainScale z` $=
     \mathrm{diag}(I_m, Z)$ recovers exact function values and scaled derivatives for all
     coefficients (`Papers.arxiv_2207_01852.fourierHermiteRealMatrix_scaled_confluentVandermonde_mulVec`,
     `Papers.arxiv_2207_01852.fourierHermiteRealMatrix_scaled_confluentEvalMatrix_mulVec`, and
     `Papers.arxiv_2207_01852.fourierExt_chebyshev500_grid_witness` in
     `Papers/arxiv_2207_01852/DiscreteSteklov.lean`).
2. **Analytic cup sloshing eigenfunctions on $(0, 1)^2$** (`vand.tex` Section 7, Example 6,
   line 411, `arXiv:2207.01852v1`): On $\Omega = (0, 1)^2$ with homogeneous Neumann conditions on
   the left, right, and bottom sides and Steklov condition $\partial_{\boldsymbol\nu} u = \lambda u$
   on the top side ($y = 1$), line 411 prints $u_n = \cos(n\pi x)\sinh(n\pi y)$ alongside
   $\lambda_n = n\pi\tanh(n\pi)$. That formula vanishes identically at $n = 0$ and fails both the
   bottom homogeneous Neumann condition ($-\partial_y u_n(x, 0) = -n\pi\cos(n\pi x) \not\equiv 0$)
   and the top Steklov condition for every $n \ge 1$; replacing $\sinh(n\pi y)$ by $\cosh(n\pi y)$
   gives the true modes $u_n(x, y) = \cos(n\pi x)\cosh(n\pi y) = \mathrm{Re}(\cos(n\pi z))$
   matching Mora, Rivera, and Rodríguez (*Math. Models Methods Appl. Sci.* 25(8):1421–1445, 2015).
   - *Counterexample*: `Papers.arxiv_2207_01852.not_isSquareCupSloshingEigenpair_paperSloshingFormula`
     in `Papers/arxiv_2207_01852/CupSloshingModes.lean` (proving failure for every $n \in \mathbb{N}$).
   - *Repaired theorem*: `Papers.arxiv_2207_01852.isSquareCupSloshingEigenpair_sloshingMode` in
     `Papers/arxiv_2207_01852/CupSloshingModes.lean` (proving all PDE and boundary conditions for
     every $n \in \mathbb{N}$).
3. **Omitted eigenvalue factor $\lambda$ in the reduced sloshing pencil** (`vand.tex` Section 7,
   Example 6, line 422, `arXiv:2207.01852v1`): Multiplying $Q_\nu \boldsymbol{\beta} = \lambda B
   Q_{00} \boldsymbol{\beta}$ (line 416) on the left by $\hat{U}^*$ yields $\hat{U}^* Q_\nu
   \boldsymbol{\beta} = \lambda \hat{U}^* B Q_{00} \boldsymbol{\beta}$, whereas line 422 omits
   $\lambda$ on the right-hand side.
   - *Counterexample*: `Papers.arxiv_2207_01852.sloshing_omitted_lambda_counterexample` in
     `Papers/arxiv_2207_01852/DiscreteSloshing.lean` (constructing an explicit 4-node boundary grid,
     isometric $\hat{U} \in \mathbb{R}^{4 \times 3}$, and fundamental eigenpair with $\lambda_1 =
     \pi\tanh\pi > 1$ satisfying $\hat{U}^\top Q_\nu \boldsymbol{\beta} = \lambda_1 \hat{U}^\top
     B Q_{00} \boldsymbol{\beta} \neq \hat{U}^\top B Q_{00} \boldsymbol{\beta}$).
   - *Repaired theorems*: `Papers.arxiv_2207_01852.sloshing_subspace_reduction_forward` and
     `Papers.arxiv_2207_01852.sloshing_subspace_reduction_iff` in
     `Papers/arxiv_2207_01852/DiscreteSloshing.lean`.
