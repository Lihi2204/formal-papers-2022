# Formalization of `arXiv:2210.14129`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jamie M. Taylor, David Pardo, and Ignacio Muga,
*A Deep Fourier Residual Method for solving PDEs using Neural Networks* (`arXiv:2210.14129v1`,
compiled source `DualNormV6.tex`).

## Scope

All mathematical definitions, propositions, lemmas, appendix spectral and discrete-transform
theorems, and analytical model-problem derivations in `DualNormV6.tex` are formalized inside
`namespace Papers.arxiv_2210_14129` and proved under standard Lean axioms. Five localized formula
discrepancies in the compiled TeX source (Table 1 Neumann constant mode, interval rescaling
normalization, Model Problem 2 Neumann sign, Model Problem 4 factor of 2, and Model Problem 6
Neumann boundary integrand) are accompanied by formal counterexample theorems and verified repairs
documented under `## Formalization Notes` below. Empirical neural-network training curves,
optimization hyperparameters, and plotted error statistics in Section 4 are numerical experiments
rather than mathematical theorems and carry no formal proof obligations.

## Module Structure

- [`Papers/arxiv_2210_14129.lean`](Papers/arxiv_2210_14129/): umbrella module re-exporting all
  five formalization modules.
- [`Defs.lean`](Papers/arxiv_2210_14129/Defs.lean): feedforward layers (`nnLayer`), boundary-condition cutoff ansätze
  (`cutoffAnsatz`), collocation and VPINN losses (`collocationLoss`, `vpinnLoss`), linear weak-form
  residuals and inf-sup stability (`linearResidual`, `IsBilinearContinuous`, `IsInfSupStable`,
  `dualNormSup`), 1D/rescaled/tensor-product Laplacian eigenbases (`IntervalBC`, `eigenvalue1D`,
  `basis1D`, `rescaledBasis1D`, `rescaledEigenvalue1D`, `tensorBasis`, `tensorEigenvalue`), DCT/DST
  matrices and quadrature operators (`dstII`, `dstIV`, `dctII`, `dctIV`, `signDiag`, `revMatrix`,
  `midpointRule`, `quadDSTII`, `quadDSTIV`, `quadDCTII`, `quadDCTIV`), and the discretised DFR loss
  (`dfrLoss`).
- [`DualNormAndNonlinear.lean`](Papers/arxiv_2210_14129/DualNormAndNonlinear.lean):
  - Section 2: Dirichlet boundary enforcement (`cutoffAnsatz_eq_on_dirichlet`) and Bessel/Parseval
    identities for the VPINN loss (`vpinnLoss_le_norm_sq`, `vpinnLoss_hasSum_norm_sq`).
  - Section 3.1: dual-norm supremum and Riesz attainment (`norm_eq_dualNormSup`,
    `exists_dualNorm_attained`), bounded invertibility and unique solvability
    (`linear_bounded_invertible_on_range`, `linear_existsUnique_of_surjective`), and two-sided
    linear residual-error equivalence (`linear_residual_error_equiv`).
  - Section 3.1.1 & Appendix C: Gâteaux Taylor remainder (`nonlinear_taylor_remainder_le`),
    Appendix C Lemmas 1–2 (`nonlinear_residual_lower_bound`, `nonlinear_residual_upper_bound`),
    Proposition 3.1 (`propNonlinearEstimate`, `propNonlinearEstimate_opNorm`,
    `propNonlinearEstimate_global_of_affine`), and infinite-dimensional nonlinear witnesses on
    `ℓ²(ℕ, ℝ)` (`propNonlinearEstimate_nonvacuous`, `nonlinear_residual_bounds_witness`).
  - Section 3.2: Proposition 3.2 (`propDualNormSeries_hasSum`, `propDualNormSeries`) and an
    infinite-dimensional witness on `ℓ²(ℕ, ℝ)` (`propDualNormSeries_witness`).
- [`LaplacianBasis.lean`](Papers/arxiv_2210_14129/LaplacianBasis.lean):
  - Appendix A & Section 3.2: abstract variational spectral theorem for `(1 - Δ)⁻¹`
    (`exists_laplacian_eigenbasis`) and concrete Sobolev instantiations on mixed-boundary subspaces
    `H¹₀(Ω) ≤ V ≤ H¹(Ω)` over bounded Lipschitz domains (`exists_sobolev_laplacian_eigenbasis_mixed`)
    and on `H¹₀(Ω)` over bounded open domains (`exists_sobolev_laplacian_eigenbasis_dirichlet`).
  - Section 3.2, Table 1: boundary conditions, strong ODE identity (`basis1D_ode`), `L²(0, π)`
    orthonormality (`basis1D_L2_orthonormal`), `H¹(0, π)` orthogonality (`basis1D_H1_orthogonal`),
    and Table 1 row-4 literal-formula counterexamples (`table1_neumann_literal_norm_sq`,
    `table1_neumann_literal_not_unit_norm`).
  - Section 3.2, Interval Rescaling: strong ODE identities (`rescaledBasis1DLiteral_ode`,
    `rescaledBasis1D_ode`), literal-rescaling counterexamples (`rescaledBasis1DLiteral_L2_norm_sq`,
    `rescaledBasis1DLiteral_not_unit_norm`), and repaired `L²(a, b)` orthonormality
    (`rescaledBasis1D_orthonormal`).
  - Sections 3.2 & 3.3.2, Tensor-Product Basis: eigenvalue lower bound (`tensorEigenvalue_ge_one`),
    `d`-dimensional PDE identity `(1 - Δ) φ_k = λ_k φ_k` (`tensorBasis_ode`), `L²((0, π)^d)`
    orthonormality (`tensorBasis_L2_orthonormal`), and `H¹((0, π)^d)` orthogonality
    (`tensorBasis_H1_orthogonal`).
- [`DiscreteTransforms.lean`](Papers/arxiv_2210_14129/DiscreteTransforms.lean):
  - Appendix B: symmetry and involution of `D` and `J`, intertwining identities
    `S^{II}_N = J C^{II}_N D` and `S^{IV}_N = J C^{IV}_N D`
    (`dstII_eq_rev_mul_dctII_mul_signDiag`, `dstIV_eq_rev_mul_dctIV_mul_signDiag`), orthogonality
    of all four transform matrices (`dctII_mul_transpose`, `dctIV_mul_transpose`,
    `dstII_mul_transpose`, `dstIV_mul_transpose`, and their transpose/inverse corollaries).
  - Appendix B, Section 3.3.1, and Section 3.4: midpoint quadrature equivalence for all four
    transforms, exactness of the `N`-point midpoint rule on low-frequency eigenfunction products
    (`midpointRule_basis1D_dd_exact`, `midpointRule_basis1D_dn_exact`,
    `midpointRule_basis1D_nd_exact`, `midpointRule_basis1D_nn_exact`), and exact boundary
    evaluation at `x = π` (`basis1D_dn_eval_pi`).
- [`ModelProblems.lean`](Papers/arxiv_2210_14129/ModelProblems.lean):
  - Model Problem 1 (`mp1Exact_weak_solution`).
  - Model Problem 2 (`mp2Exact_weak_solution_repaired`, `mp2_literal_sign_counterexample`).
  - Model Problem 3 (`mp3Exact_weak_solution`, `mp3Exact_deriv_jump`,
    `mp3StrongTilde_contDiff_one`, `mp3StrongTilde_ode`, `mp3StrongTilde_unique`).
  - Model Problem 4 (`mp4Literal_integral`, `mp4_literal_factor_two_counterexample`,
    `mp4Exact_weak_solution_repaired`).
  - Model Problem 5 (`mp5GradEnergy_strictConvex`, `mp5ValEnergy_strictConvex`,
    `mp5Functional_eulerLagrange`, `mp5Functional_unique_critical`).
  - Model Problem 6 (`mp6Exact_continuous`, `mp6Exact_dirichlet_bc`, `mp6Weight_neumann_deriv_pi`,
    `mp6Exact_flux_eq_weight_grad`, `mp6_repaired_weak_solution`, `mp6_neumann_disagree_midpoint`,
    `mp6_literal_neumann_counterexample`).

## Formalization Notes

Five localized formula discrepancies were encountered in the compiled TeX source
(`DualNormV6.tex`, `arXiv:2210.14129v1`). Each is accompanied by a
formal counterexample theorem and a verified repair proved under standard Lean axioms in
`Papers/arxiv_2210_14129/`:

1. **Table 1, row 4 (`Γ_D = ∅`, `k = 1` constant mode normalization; `DualNormV6.tex:461`, Section 3.2)**:
   For homogeneous Neumann boundary conditions `Γ_D = ∅`, the printed formula is
   $\varphi_k(x) = \sqrt{2/\pi}\cos((k - 1)x) - \delta_{k1}\pi^{-1/2}$. At $k = 1$, this evaluates
   to $(\sqrt{2} - 1)\pi^{-1/2}$, whose squared $L^2(0, \pi)$ norm is $(\sqrt{2} - 1)^2 \neq 1$.
   Formalized in `Papers.arxiv_2210_14129.table1_neumann_literal_norm_sq` and
   `Papers.arxiv_2210_14129.table1_neumann_literal_not_unit_norm` (`LaplacianBasis.lean`).
   **Repair**: use $\varphi_1(x) = \pi^{-1/2}$ for $k = 1$ and
   $\varphi_k(x) = \sqrt{2/\pi}\cos((k - 1)x)$ for $k \ge 2$ (`basis1D .neumannNeumann`), verified
   $L^2(0, \pi)$-orthonormal (`basis1D_L2_orthonormal`) and $H^1(0, \pi)$-orthogonal
   (`basis1D_H1_orthogonal`).

2. **Interval rescaling normalization on `(a, b)` (`DualNormV6.tex:471-474`, Section 3.2)**:
   The printed rescaled basis function $\tilde{\varphi}_k(x) = \varphi_k(\pi(x - a)/(b - a))$ omits
   the Jacobian factor $\sqrt{\pi/(b - a)}$, so its squared $L^2(a, b)$ norm equals $(b - a)/\pi$,
   which differs from $1$ whenever $b - a \neq \pi$. Formalized in
   `Papers.arxiv_2210_14129.rescaledBasis1DLiteral_L2_norm_sq` and
   `Papers.arxiv_2210_14129.rescaledBasis1DLiteral_not_unit_norm` (`LaplacianBasis.lean`).
   **Repair**: multiply by $\sqrt{\pi/(b - a)}$ (`rescaledBasis1D`), verified $L^2(a, b)$-orthonormal
   (`rescaledBasis1D_orthonormal`) and satisfying the rescaled eigenfunction ODE
   (`rescaledBasis1D_ode`).

3. **Model Problem 2, sign of the Neumann boundary term (`DualNormV6.tex:960`, Section 4.1)**:
   For $u^*(x) = \tanh(a(x - \pi/2)) + \tanh(a\pi/2)$ on $(0, \pi)$ with $u(0) = 0$, the weak
   formulation prints $+ a\,\mathrm{sech}(a\pi/2)^2 v(\pi)$, whereas integration by parts gives
   $+(u^*)'(\pi)v(\pi) = +a\,\mathrm{sech}(a\pi/2)^2 v(\pi)$, requiring a minus sign in the weak
   residual. With the printed plus sign, testing at $a = 1$ with $v(x) = x$ yields
   $2\pi / \cosh(\pi/2)^2 > 0$. Formalized in
   `Papers.arxiv_2210_14129.mp2_literal_sign_counterexample` (`ModelProblems.lean`).
   **Repair**: replace $+a\,\mathrm{sech}(a\pi/2)^2 v(\pi)$ with
   $-a\,\mathrm{sech}(a\pi/2)^2 v(\pi)$, verified in `mp2Exact_weak_solution_repaired`.

4. **Model Problem 4, factor of `2` in the point-source exact solution (`DualNormV6.tex:1803-1808`, Section 4.2)**:
   For $\int_0^\pi u'(x)v'(x)\,dx - v(\pi/2) = 0$ ($v \in H^1_0(0, \pi)$), the printed solution
   $u^*(x) = \frac{\pi}{2} - |x - \frac{\pi}{2}|$ satisfies $\int_0^\pi (u^*)'(x)v'(x)\,dx = 2v(\pi/2)$
   rather than $v(\pi/2)$; for $v(x) = \sin x$, the literal residual equals $1 \neq 0$. Formalized in
   `Papers.arxiv_2210_14129.mp4Literal_integral` and
   `Papers.arxiv_2210_14129.mp4_literal_factor_two_counterexample` (`ModelProblems.lean`).
   **Repair**: scale by $1/2$ to $u^*(x) = \frac{1}{2}(\frac{\pi}{2} - |x - \frac{\pi}{2}|)$
   (`mp4Exact`), verified in `mp4Exact_weak_solution_repaired`.

5. **Model Problem 6, Neumann boundary integrand on `x_2 = π` (`DualNormV6.tex:2145`, Section 4.2)**:
   For $u^*(x) = \sigma(x)^{-1} w(x)$ with
   $w(x_1, x_2) = (x_1 - \pi)(x_2 - \pi)x_1 x_2(1 - |x - (\pi/2, \pi/2)|^2)$, the printed Neumann
   boundary integrand along $x_2 = \pi$ has factor $1 - \pi$, whereas the exact outward normal flux
   is $\sigma\partial_{x_2} u^*(x_1, \pi) = \partial_{x_2} w(x_1, \pi) = \pi(x_1 - \pi)x_1(1 - (x_1 - \pi/2)^2 - (\pi/2)^2)$.
   For $v(x_1, x_2) = \sin(x_1)\sin(x_2/2)$, the literal 2D weak residual evaluates to
   $\pi(6\pi^2 - 4\pi - 48) < 0$. Formalized in
   `Papers.arxiv_2210_14129.mp6_neumann_disagree_midpoint` and
   `Papers.arxiv_2210_14129.mp6_literal_neumann_counterexample` (`ModelProblems.lean`).
   **Repair**: use the exact normal derivative (`mp6NeumannRepaired`), verified in
   `mp6Weight_neumann_deriv_pi` and `mp6_repaired_weak_solution`.

## Source & Attribution

- **Title**: *A Deep Fourier Residual Method for solving PDEs using Neural Networks*
- **Author(s)**: Jamie M. Taylor, David Pardo, Ignacio Muga
- **Copyright**: Copyright © 2022 Jamie M. Taylor, David Pardo, Ignacio Muga (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.14129v1 (`arXiv:2210.14129v1`); arXiv math.NA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
