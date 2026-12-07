# Guiding Continuous Operator Learning Through Physics-Based Boundary Constraints

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the mathematical theory, algorithms, complexity and error bounds, and
analytical PDE benchmarks from Nadim Saad, Gaurav Gupta, Shima Alizadeh, and Danielle C. Maddix,
*Guiding continuous operator learning through Physics-based boundary constraints*
(`arXiv:2212.07477v2`, ICLR 2023).

## Formalization Notes

All notes below concern compiled text in Nadim Saad, Gaurav Gupta, Shima Alizadeh, and Danielle C.
Maddix, *Guiding continuous operator learning through Physics-based boundary constraints*
(`arXiv:2212.07477v2`). Each item includes a verified counterexample and adjusted formulation proved under
standard Lean axioms inside `namespace Papers.arxiv_2212_07477`.

### 1. Periodic $L^2$ and Discrete $\ell^2$ Error Factors (`src/appendix.tex:470`, `508`)

- **Compiled location**: Lemma 5 (Appendix C.4, `src/appendix.tex:465, 470`) and Corollary 1
  (Appendix C.4, `src/appendix.tex:508`).
- **Note**: At $\alpha = \beta = 1/2$ under $\alpha + \beta = 1$, the minimized bound in Lemma 5
  (`src/appendix.tex:470`) writes
  $\|u(x,t) - \tilde u(x,t)\|_{L^2} \le \frac{1}{2}|u(x_0,t) - u(x_{N-1},t)|$, whereas the
  general formula (`src/appendix.tex:465`) with $(1 - 1/2)^2 + (1 - 1/2)^2 = 1/2$ evaluates to
  $\frac{1}{\sqrt{2}} |u(x_0,t) - u(x_{N-1},t)|$. Correspondingly, in Corollary 1
  (`src/appendix.tex:508`), substituting $|u[0](t) - u[N-1](t)| = 2|u[0](t) - \tilde u[0](t)|$
  yields $\|\mathbf{u}(t) - \tilde{\mathbf{u}}(t)\|_2 = \sqrt{2}\,|\mathbf{u}[0](t) - \tilde{\mathbf{u}}[0](t)|$
  rather than $\le \frac{1}{2}|\mathbf{u}[0](t) - \tilde{\mathbf{u}}[0](t)|$.
- **Counterexamples**:
  - `Papers.arxiv_2212_07477.periodic_error_half_counterexample` (`ErrorBounds.lean`): constructs
    $\mu = \delta_0 + \delta_1$, $K(x,y) = x$, and $u_0 \equiv 1$, where
    $\|u - \tilde u\|_{L^2(\mu)} = \frac{1}{\sqrt{2}} |u(0) - u(1)| = \sqrt{2} > 1 = \frac{1}{2}|u(0) - u(1)|$.
  - `Papers.arxiv_2212_07477.periodic_discrete_corollary_half_counterexample` (`ErrorBounds.lean`):
    on $N = 2$ with $K = \begin{pmatrix} 2 & 1 \\ 1 & 1 \end{pmatrix}$ and $u_0 = (1, 0)^T$,
    $\|\mathbf{u} - \tilde{\mathbf{u}}\|_2 = \sqrt{2}\,|\mathbf{u}[0] - \tilde{\mathbf{u}}[0]| = \sqrt{2}/2 > 1/4$.
- **Repairs**: `periodic_error_factor_min`, `lemma_error_periodic_continuous_half` (factor
  $1/\sqrt{2}$), and `lemma_error_periodic_discrete_half` (factor $\sqrt{2}$).

### 2. Atomic Boundary Mass for Continuous Point-Indicator Kernels (`src/methods.tex:17-18`, `src/appendix.tex:49-82, 477-497, 515-550`)

- **Compiled location**: Proposition 1 (`src/methods.tex:17-18`), Appendix B
  (`src/appendix.tex:49-82`), and continuous error derivations in Appendix C.4
  (`src/appendix.tex:477-497, 515-550`).
- **Note**: The continuous point-indicator kernels
  $K(x_0, y) = \frac{\alpha_{\mathrm{D}}(x_0,t)}{\alpha_{\mathrm{D}}(x_0,0)}\mathbf{1}(y = x_0)$ and
  $K_x(x_0, y) = \frac{\alpha_{\mathrm{N}}(x_0,t)}{u_0(x_0)}\mathbf{1}(y = x_0)$, as well as $L^2(\Omega)$
  error integrals evaluated at singletons $\{x_0\}, \{x_{N-1}\}$, vanish identically when integrated
  against pure nonatomic Lebesgue measure $dy$ because singletons have Lebesgue measure zero.
- **Counterexample**: `Papers.arxiv_2212_07477.proposition_general_dirichlet_lebesgue_counterexample`
  (`ContinuousKernel.lean`): proves that for $K(0, y) = \mathbf{1}_{\{0\}}(y)$ under
  `MeasureTheory.volume.restrict (Set.Icc 0 1)`, `integralKernelOp` evaluates to $0 \ne 1$.
- **Repairs**: State continuous point-indicator propositions and boundary-concentrated $L^2(\mu)$
  error identities with a measure $\mu$ carrying boundary point mass $\mu(\{x_0\}) = 1$ (and
  $\mu(\{x_1\}) = 1$ for two-endpoint periodic error), as realized by `volume.restrict (Ioo 0 1) + dirac 0`
  in `proposition_general_dirichlet`, `proposition_general_dirichlet_corner`,
  `proposition_general_neumann`, `proposition_general_neumann_corner`, `dirichlet_atomic_witness`,
  `neumann_smooth_witness_hasDerivAt`, `lemma_error_periodic_continuous`, and
  `lemma_error_dirichlet_schur`.

### 3. Continuous Dirichlet Error Requires the Interior Schur Update (`src/appendix.tex:517-529`)

- **Compiled location**: Lemma 6 (Appendix C.4, `src/appendix.tex:517-529`, proof at
  `src/appendix.tex:531-551`).
- **Note**: The lemma statement defines $\tilde K(x, y)$ piecewise with only row $x_0$
  replaced ($C\,\mathbf{1}(y = x_0)$ for $x = x_0$, and unchanged $K(x, y)$ for $x \neq x_0$),
  whose true $L^2(\mu)$ error is $|u(x_0,t) - \alpha_{\mathrm{D}}(x_0,t)|$ (matching
  `src/appendix.tex:548-549`), yet states the Schur-corrected identity at `src/appendix.tex:526`
  involving
  $(u(x_0,t) - K(x_0,x_0)u_0(x_0))^2 \bigl(\frac{\int K(x,x_0)^2\,dx}{K(x_0,x_0)^2} - 1\bigr)$,
  which corresponds to subtracting the rank-1 Schur term $K(x,x_0)K(x_0,y)/K(x_0,x_0)$ for $x, y \ne x_0$.
- **Counterexample**: `Papers.arxiv_2212_07477.dirichlet_piecewise_eq_counterexample`
  (`ErrorBounds.lean`): on $\mu = \delta_0 + \delta_1$, $K \equiv 1$, $u_0 \equiv 1$, and
  $\alpha_t = 0$, the piecewise kernel yields $L^2(\mu)$ error $2$ whereas the Schur-corrected
  display (`src/appendix.tex:526`) evaluates to $\sqrt{5}$.
- **Repairs**: `lemma_error_dirichlet_piecewise_norm` (exact norm $|u(x_0) - \alpha_t|$ for
  `dirichletContinuousPiecewiseKernel`), `lemma_error_dirichlet_schur_norm` (exact norm matching
  the display at `src/appendix.tex:526` for `dirichletContinuousSchurKernel`), and
  `dirichlet_schur_witness_eq` (verifying $\sqrt{5}$ on the counterexample data).

### 4. Neumann Row-0 Off-Diagonal Sign and Appendix Derivation Display (`src/appendix.tex:209`, `401`)

- **Compiled location**: Proof of Lemma 3 (Appendix C.1, `src/appendix.tex:209`) and the final
  display of the Neumann algorithm derivation in Appendix C.2.2 (`src/appendix.tex:401`).
- **Note**:
  1. At `src/appendix.tex:209`, the prose summary omits the leading minus sign from
     `src/appendix.tex:205`, writing
     $(K_{\mathrm{bdy}})_{0,j} = \sum_{k>0} \frac{c_k}{c_0} (K_{\mathrm{bdy}})_{k,j}$
     instead of $-\sum_{k>0} \frac{c_k}{c_0} (K_{\mathrm{bdy}})_{k,j}$ required by Lemma 2
     (`src/appendix.tex:146`).
  2. At `src/appendix.tex:401`, the final display retains an extraneous factor $\hat{\mathbf{y}}[0]$
     in $\frac{\alpha_{\mathrm{N}}(x_0,t)}{c_0}\hat{\mathbf{y}}[0] - \sum_{k>0} \frac{c_k}{c_0}\hat{\mathbf{y}}[k]$
     even though $\hat{\mathbf{y}}[0] = K_{0,0}\mathbf{u}_0[0]$ already cancelled with the
     denominator in `src/appendix.tex:382-395`; Algorithm 2 (`src/methods.tex:84`) omits this
     extraneous factor and is exact.
- **Counterexamples**:
  - `Papers.arxiv_2212_07477.appendix_neumann_offdiag_sign_counterexample` (`KernelMatrices.lean`):
    on $K = \begin{pmatrix} 1 & 1 \\ 1 & 2 \end{pmatrix}$ and $c = (1, 1)^T$, $(K_{\mathrm{bdy}})_{0,1} = -1 \ne 1$.
  - `Papers.arxiv_2212_07477.neumann_appendix_display_counterexample` (`AlgorithmsComplexity.lean`):
    on $K = I_2$, $u_0 = (2, 0)^T$, $c = (1, 1)^T$, $\alpha_{\mathrm{N}} = 1$, the appendix display
    gives discrete Neumann derivative $2 \ne 1$, whereas `neumannAlgo` gives $1$.
- **Repairs**: `lemma_neumann` (negative sum `-∑ k > 0, (c k / c 0) * K_bdy k j`) and
  `neumannAlgo_bc` (`discreteNeumannOp c (neumannAlgo K_op u₀ αN c) = αN`).

## Source & Attribution

- **Title**: *Guiding continuous operator learning through Physics-based boundary constraints*
- **Author(s)**: Nadim Saad, Gaurav Gupta, Shima Alizadeh, Danielle C. Maddix
- **Copyright**: Copyright © 2022 Nadim Saad, Gaurav Gupta, Shima Alizadeh, Danielle C. Maddix (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.07477 (`arXiv:2212.07477v2`); ICLR 2023
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2212_07477` and compile with zero `sorry`s
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external
axioms or conjectural hypotheses.

Formalized mathematical content (following compiled `boon.tex` and `src/`):
- **Section 2 & Appendix A** (`BoundaryOperators`): interior/boundary topology, BVP formulation,
  Table 1 linear boundary constraints (Dirichlet, Neumann, periodic), boundary solution subspace
  $\mathcal{U}_{\mathrm{bdy}} = \mathcal{U}_0 \cap \partial\mathcal{U}$, Sobolev spaces
  $\mathcal{H}^{k,2}$ via `TauCeti.Wkp`, compact Hilbert–Schmidt integral kernel operators via
  `MeasureTheory.regularKernelCLM`, boundary error functional $\mathcal{E}_{\mathrm{bdy}}$, and
  uniform discretization grids and matrix/stencil operators.
- **Section 3.1 & Appendix B** (`ContinuousKernel`): Proposition 1 for periodic, Dirichlet
  (with atomic boundary measure $\mu(\{x_0\}) = 1$), and Neumann (via dominated differentiation
  under the integral sign) kernels, together with $\varepsilon'$-perturbation corner cases for
  $\alpha_{\mathrm{D}}(x_0, 0) = 0$ and $u_0(x_0) = 0$.
- **Section 3.2 & Appendix C.1** (`KernelMatrices`): Theorem 1 (`theorem_existence_operator`),
  Dirichlet, two-endpoint Dirichlet, Neumann, and periodic matrix factorizations, and Neumann
  discretization sufficiency.
- **Section 3.2 & Appendix C.2–C.3** (`AlgorithmsComplexity`): matrix-free Algorithms 1–3,
  equivalence with matrix-factorized kernels, unconditional BC satisfaction (including
  $u_0[0] = 0$), general operator existence, straight-line kernel-oracle AST proof of Theorem 2
  (`theorem_alg_complexity`: $\le 3$ kernel calls, $O(N_{\mathcal{K}})$ ops, $O(N)$ space),
  resolution independence, and multi-layer nonlinear BOON stacks (`evalBOONStack`).
- **Section 3.2 & Appendix C.4** (`ErrorBounds`): Theorem 3 (`theorem_boundedness`), sharp
  continuous and discrete $L^2/\ell^2$ error identities for periodic, Dirichlet (piecewise and
  Schur-corrected), and Neumann kernels, Frobenius operator-norm estimates, and the universal-FNO
  triangle bound.
- **Section 4 & Appendix D** (`DirichletBenchmarks`, `NeumannBenchmarks`): analytical PDE
  solutions, initial/boundary conditions, and finite-difference stencils for 1D Stokes' second
  problem, 1D viscous Burgers' equation (Dirichlet Riemann shock & periodic BC compatibility), 2D
  incompressible Navier–Stokes lid-driven cavity flow (wall vorticity BCs, vorticity transport via
  Clairaut symmetry, and Taylor–Green decaying vortex), 1D inhomogeneous heat equation series with
  Neumann BCs, one-sided 1st/2nd-order Neumann stencils, and 2D wave equation with Neumann BCs.

Out of mathematical scope: empirical neural-network training schedules, hyperparameters, runtime
tables, and numerical test-error plots in Section 4 and Appendix E (Tables 2–16, Figures 1, 3,
and 4) are experimental benchmarks rather than mathematical theorems.

See `## Formalization Notes` for four verified discrepancies in `arXiv:2212.07477v2` together with
compiling counterexamples and adjusted formulations.

## Module Map

- [Papers/arxiv_2212_07477.lean](Papers/arxiv_2212_07477/): umbrella module exporting all seven submodules.
- [BoundaryOperators.lean](Papers/arxiv_2212_07477/BoundaryOperators.lean): BVP spaces, linear BC traces, Sobolev/integral operators, boundary errors, and discrete grid/kernel operators.
- [ContinuousKernel.lean](Papers/arxiv_2212_07477/ContinuousKernel.lean): Proposition 1 continuous kernel identities, corner cases, Lebesgue counterexample, and witnesses.
- [KernelMatrices.lean](Papers/arxiv_2212_07477/KernelMatrices.lean): Theorem 1 discrete matrix factorizations, lemmas, and refinement existence.
- [AlgorithmsComplexity.lean](Papers/arxiv_2212_07477/AlgorithmsComplexity.lean): Algorithms 1–3, oracle AST complexity (Theorem 2), resolution independence, and multi-layer BOON stacks.
- [ErrorBounds.lean](Papers/arxiv_2212_07477/ErrorBounds.lean): continuous and discrete $L^2/\ell^2$ error estimates and Boundedness Theorem (Theorem 3).
- [DirichletBenchmarks.lean](Papers/arxiv_2212_07477/DirichletBenchmarks.lean): 1D Stokes' second problem, 1D Burgers' shock, and 2D Navier–Stokes lid-driven cavity / Taylor–Green vortex.
- [NeumannBenchmarks.lean](Papers/arxiv_2212_07477/NeumannBenchmarks.lean): 1D inhomogeneous Neumann heat series, one-sided finite-difference stencils, 2D wave equation, and periodic Burgers' compatibility.
- `## Formalization Notes`: verified source discrepancies, counterexamples, and adjusted formulations.
