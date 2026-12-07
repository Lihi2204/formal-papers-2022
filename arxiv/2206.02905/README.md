# Adjoint-based Adaptive Multi-Level Monte Carlo for Differential Equations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Adjoint-based Adaptive Multi-Level Monte Carlo for Differential Equations*
- **Author(s)**: Jehanzeb Chaudhry, Zachary Stevens
- **Copyright**: Copyright © 2022 Jehanzeb Chaudhry, Zachary Stevens (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.02905 (`arXiv:2206.02905v1`); arXiv math.NA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification Status

This directory formalizes the mathematical definitions, well-posedness results, adjoint-based
*a posteriori* error representations, mesh-refinement optimality results, adaptive Multi-Level
Monte Carlo (MLMC) stopping-criterion guarantees, and differential-equation application models of
`arXiv:2206.02905v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
with zero custom axioms or external megatheorems.

- **Formalized mathematical content**:
  - **Section 2**: Monte Carlo and $L$-level MLMC estimators, telescoping expectation identities,
    bias--variance decomposition of the Mean Squared Error (MSE), Bessel sample variance and
    adjoint-estimated empirical bias/MSE functionals, two-level sample-cost laws, and Giles's
    Lagrange-multiplier optimal sample allocation (reusing canonical definitions and
    probability-space theorems from
    `PaperLib.Probability.MonteCarlo.Multilevel.{Basic,Allocation}`).
  - **Section 3 & Section 6.1**: Variational stationary PDEs, formal adjoints, standard
    $L^2$-pairing quantities of interest (QoIs), initial-value ODE systems in strong and weak
    forms, standard point-evaluation ODE QoIs, nonstandard threshold/time-to-event QoIs
    $H(u, \hat{t}) = \min \{t \in (\hat{t}, T] : u(t) \cdot \psi = R\}$, degree-$q$ continuous
    Lagrange finite element / Continuous Galerkin formulations, Lax--Milgram existence and
    uniqueness for coercive stationary Continuous Galerkin solutions
    (`existsUnique_isContinuousGalerkinStationarySolution*` and finite-element hat-function
    witness), backward linearized and secant-averaged adjoint ODE existence and uniqueness
    (`exists_isLinearizedODEAdjointSolutionOn*`, `exists_isODEAdjointSolutionOn`), and
    step-by-step Crank--Nicolson existence, nodal uniqueness, sufficient invertibility criteria,
    and piecewise temporal DWR error decomposition for `cG(1)` linear ODEs
    (`exists_isContinuousGalerkinLinearODESolutionP1*`,
    `continuousGalerkinP1_temporal_error_decomposition`).
  - **Section 4 (Theorems 4.1--4.3)**:
    - *Theorem 4.1*: Stationary variational PDE adjoint error representation
      $(e, \psi) = (\mathcal{D}_1 U, \mathcal{D}_2 \phi) - (f, \phi)$, Continuous Galerkin
      orthogonality, and finite-partition elementwise DWR decomposition
      $\sum_{\tau \in \mathcal{T}} e_\tau$.
    - *Theorem 4.2*: Time-dependent ODE standard QoI adjoint error representation
      $e(t^*) \cdot \psi = \int_0^{t^*} (f(U(t), t) \cdot \phi(t) -
      \dot{U}(t) \cdot \phi(t))\,\mathrm{d}t$ via the secant-averaged Jacobian
      $\overline{A_{u,U}(t)} = \int_0^1 D_z f(s u + (1 - s) U, t)\,\mathrm{d}s$, temporal
      subinterval decomposition, and exact coincidence of secant and linearized adjoints for
      linear ODEs.
    - *Theorem 4.3*: Nonstandard time-to-event QoI Taylor error representation with explicit
      quadratic remainder bounds $\mathcal{R}_1 = \mathcal{O}((t_t - t_c)^2)$ and
      $\mathcal{R}_2 = \mathcal{O}(\lVert u(t_c) - U(t_c)\rVert^2)$, leading-order two-adjoint
      approximation, and temporal decomposition (with the denominator sign convention documented
      and verified under `## Formalization Notes` below).
  - **Section 5**: Multi-sample Dual-Weighted-Residual (DWR) union marking, meso-scale
    accumulated error cancellation, global error-minimization optimality of the fixed-resource
    meso-scale step allocation $\widehat{N}_i$ via Hölder's inequality, non-coarsening common
    meso-grid refinement, and MSE $< \varepsilon$ stopping-criterion guarantees for Algorithm 1.
  - **Section 6**: Concrete ODE and PDE specializations and adjoint error identities for the
    forced damped harmonic oscillator (standard and nonstandard QoIs, plus unconditional `cG(1)`
    step-by-step well-posedness for all positive step sizes), the nonlinear Lorenz system, the
    planar two-body problem away from collision, and the 2D stationary advection--diffusion
    equation on `TauCeti.W1p0` over $(0, 3) \times (0, 1)$ including unconditional Lax--Milgram
    primal and adjoint weak-solution existence and uniqueness
    (`existsUnique_isAdvDiffWeakSolution`, `existsUnique_isAdvDiffAdjointWeakSolution`) and
    nonzero Section 6.5 existence witnesses (`exists_advDiff_solution_witness`).
- **Numerical experiments note**: Floating-point Monte Carlo simulation tables (Tables 1--28) and
  plotted mesh visualizations (Figures 1--9) in Section 6 report numerical experiments rather than
  mathematical theorems.

## Module Structure

- `Papers/arxiv_2206_02905.lean`: Top-level umbrella module re-exporting all formalization leaves.
- `Papers/arxiv_2206_02905/Defs.lean`: Core definitions of variational PDEs/ODEs, standard and
  nonstandard QoIs, secant-averaged and linearized adjoint problems, local error contributions, and
  continuous Lagrange / Continuous Galerkin spaces.
- `Papers/arxiv_2206_02905/AdjointError.lean`: Proofs of Theorems 4.1 and 4.2, Galerkin
  orthogonality, spatial and temporal error decompositions, and intended-domain witnesses.
- `Papers/arxiv_2206_02905/NonstandardQoI.lean`: Attainment and multi-occurrence properties of
  time-to-event QoIs, proof of Theorem 4.3 with quadratic Taylor remainder bounds, leading-order
  two-adjoint decomposition, and sign-convention counterexamples.
- `Papers/arxiv_2206_02905/AdaptiveRefinement.lean`: Adjoint-estimated MLMC bias/MSE bridges,
  Giles sample allocation and ratio-sum counterexample, multi-sample DWR union marking, meso-scale
  fixed-resource optimization, common meso-refinement, and Algorithm 1 convergence guarantees.
- `Papers/arxiv_2206_02905/ODEExamples.lean`: Formalized ODE models and specialized adjoint error
  representations for the harmonic oscillator, Lorenz equations, and planar two-body problem
  (Sections 6.2--6.4).
- `Papers/arxiv_2206_02905/AdvectionDiffusion.lean`: Formalized 2D stationary advection--diffusion
  equation on `TauCeti.W1p0` over $(0, 3) \times (0, 1)$, Sobolev product integration by parts,
  adjoint error representation, Lax--Milgram primal and adjoint existence and uniqueness, and
  Section 6.5 nonzero solution witness.
- `Papers/arxiv_2206_02905/StationaryGalerkinWellPosedness.lean`: Lax--Milgram existence,
  uniqueness, and `P1` hat-function witness for coercive stationary Continuous Galerkin
  formulations (`IsContinuousGalerkinStationarySolution`), plus existence and uniqueness of
  backward linearized and secant-averaged ODE adjoint solutions
  (`IsLinearizedODEAdjointSolutionOn`, `IsODEAdjointSolutionOn`).
- `Papers/arxiv_2206_02905/TemporalGalerkinWellPosedness.lean`: Step-by-step Crank--Nicolson
  existence and nodal uniqueness for `IsContinuousGalerkinLinearODESolutionP1`, sufficient
  invertibility criteria (small step size, accretive operators, damped harmonic oscillator),
  equivalence with `IsContinuousGalerkinODESolution` at $q = 1$, piecewise temporal DWR error
  decomposition, and multi-step `NStar = 2` witness.

## Formalization Notes

The following statement discrepancies in compiled formulas of Jehanzeb Chaudhry and Zachary
Stevens, *Adjoint-based Adaptive Multi-Level Monte Carlo for Differential Equations*
(`arXiv:2206.02905v1`, `main.tex`), were identified during
formalization and verified with machine-checked counterexamples and sharp repairs under standard
Lean axioms.

### 1. Unweighted Ratio Sum in Giles Optimal Sample Allocation (Section 2.1, eq. (2.11), `main.tex:120-122`, `arXiv:2206.02905v1`)

- **Compiled statement (eq. (2.11))**: Minimizing total computational cost
  $\sum_{\ell=0}^{L-1} N_\ell C_\ell$ subject to the total variance constraint
  $\sum_{\ell=0}^{L-1} V_\ell / N_\ell < \varepsilon / 2$ via Lagrange multipliers is stated to
  yield
  $$N_{\ell,\mathrm{opt}} = \left\lceil \frac{2}{\varepsilon} \sqrt{\frac{V_\ell}{C_\ell}} \sum_{k=0}^{L-1} \sqrt{\frac{V_k}{C_k}} \right\rceil.$$
- **Discrepancy**: In the summation factor over $k$, dividing by $\sqrt{C_k}$ rather than
  multiplying by $\sqrt{C_k}$ omits $C_k$ from the Lagrange multiplier
  $\lambda = \frac{\varepsilon}{2} (\sum_{k=0}^{L-1} \sqrt{V_k C_k})^{-1}$ (cf. M. B. Giles,
  *Acta Numerica* 24, 2015). When level costs are non-unit ($C_k > 1$), the unweighted ratio-sum
  formula under-allocates samples and can violate the variance bound
  $\sum_{\ell=0}^{L-1} V_\ell / N_\ell \le \varepsilon / 2$ even after integer ceiling rounding.
- **Formalization & counterexample**:
  - Repaired allocation: `ProbabilityTheory.mlmcOptimalSampleCount` and
    `Papers.arxiv_2206_02905.gilesOptimalSampleCount_variance_le` prove
    $\sum_{\ell=0}^{L-1} V_\ell / N_{\ell,\mathrm{opt}} \le \varepsilon / 2$ for the
    product-weighted sum $\sum_{k=0}^{L-1} \sqrt{V_k C_k}$, and
    `Papers.arxiv_2206_02905.ratioSampleCount_eq_gilesOptimalSampleCount_of_unit_cost` shows
    the two formulas coincide when $C_k = 1$ for all $k < L$.
  - Machine-checked counterexample
    (`Papers.arxiv_2206_02905.mlmcRatioSampleCount_variance_gt_half_eps_counterexample` in
    `Papers/arxiv_2206_02905/AdaptiveRefinement.lean`): for $L = 1$, $\varepsilon = 1$, $V_0 = 1$,
    and $C_0 = 9$, eq. (2.11) evaluates to
    $\lceil 2 \cdot \frac{1}{3} \cdot \frac{1}{3} \rceil = \lceil 2 / 9 \rceil = 1$, giving total
    variance $V_0 / N_{0,\mathrm{ratio}} = 1 > 1 / 2 = \varepsilon / 2$.

### 2. Denominator Sign in Nonstandard QoI Error Representation (Section 4.2.2, Theorem 4.3, eqs. (4.16)–(4.17), `main.tex:328-342`, `arXiv:2206.02905v1`)

- **Compiled statement (eqs. (4.16) and (4.17))**: For
  $t_t = Q_{\mathrm{NS}}(u)$, $t_c = Q_{\mathrm{NS}}(U)$, and $e(t) = u(t) - U(t)$, Theorem 4.3
  states
  $$t_t - t_c = \frac{e(t_c) \cdot \psi + \mathcal{R}_1}{f(t_c) \cdot \psi + e(t_c) \cdot \nabla_u[\psi \cdot f] + \mathcal{R}_2}$$
  with $\mathcal{R}_1 = \mathcal{O}((t_t - t_c)^2)$ and
  $\mathcal{R}_2 = \mathcal{O}(\lvert u - U \rvert^2)$.
- **Discrepancy**: Because $u(t_t) \cdot \psi = R = U(t_c) \cdot \psi$, first-order Taylor
  expansion of $t \mapsto u(t) \cdot \psi$ around $t_c$ gives
  $$0 = (u(t_t) - U(t_c)) \cdot \psi = e(t_c) \cdot \psi + (t_t - t_c)\bigl(f(u(t_c), t_c) \cdot \psi\bigr) + \mathcal{R}_1,$$
  so solving for $t_t - t_c$ introduces a minus sign:
  $$t_t - t_c = -\frac{e(t_c) \cdot \psi + \mathcal{R}_1}{f(U(t_c), t_c) \cdot \psi + e(t_c) \cdot \nabla_u[\psi \cdot f](U(t_c), t_c) + \mathcal{R}_2}.$$
  Indeed, in Section 6.2.2 (`main.tex:738-740`), for the linear system
  $\dot{u} = \tilde{f}(t) - A u$, the denominator is written as
  $A^\top \psi \cdot U(t_c) - \psi \cdot \tilde{f}(t_c) + A^\top \psi \cdot e(t_c) = -\bigl(f(U(t_c), t_c) \cdot \psi + e(t_c) \cdot \nabla_u[\psi \cdot f]\bigr)$,
  which includes this minus sign.
- **Formalization & counterexample**:
  - Repaired theorem: `Papers.arxiv_2206_02905.nsqoi_error_representation` in
    `Papers/arxiv_2206_02905/NonstandardQoI.lean` proves the exact identity with explicit
    quadratic Taylor bounds `abs_nsqoiTimeRemainder_le` and `abs_nsqoiStateRemainder_le`, and
    `nsqoi_linear_ode_denominator_eq` proves exact agreement with the linear-ODE denominator in
    Section 6.2.2 (`main.tex:739`).
  - Machine-checked counterexample
    (`Papers.arxiv_2206_02905.nsqoi_unrepaired_sign_counterexample` in
    `Papers/arxiv_2206_02905/NonstandardQoI.lean`): on $\mathbb{R}^1$ with $\dot{u} = 1$,
    $u(0) = 0$, $\psi = 1$, $R = 2$, $T = 5$, $\hat{t} = 0$, true solution $u(t) = t$ ($t_t = 2$),
    and family $U_\delta(t) = (1 + \delta)t$ ($U_\delta(0) = u(0) = 0$,
    $t_c(\delta) = 2 / (1 + \delta)$), for any remainders satisfying
    $\lvert \mathcal{R}_1(\delta) \rvert \le C_1 (t_t - t_c(\delta))^2$ and
    $\lvert \mathcal{R}_2(\delta) \rvert \le C_2 \lVert u(t_c(\delta)) - U_\delta(t_c(\delta)) \rVert^2$
    there exists $\delta > 0$ for which the unnegated ratio in eq. (4.16) has the
    opposite sign from $t_t - t_c(\delta) > 0$.

### 3. Nonlinear Denominator Formula in Sections 6.3--6.4 (`main.tex:892-895`, `arXiv:2206.02905v1`)

- **Compiled statement**: For the nonlinear Lorenz and two-body ODEs, the leading-order NSQoI error
  denominator is written as
  $$(\nabla_u f(t_c))^\top \psi \cdot U(t_c) - \psi \cdot f(t_c) + (\nabla_u f(t_c))^\top \psi \cdot e(t_c).$$
- **Discrepancy**: Substituting $A = \nabla_u f(U(t_c), t_c)$ directly into the linear-system
  denominator $A^\top \psi \cdot U(t_c) - \psi \cdot \tilde{f}(t_c) + A^\top \psi \cdot e(t_c)$ of
  Section 6.2.2 double-counts the linear part on $U(t_c)$ and flips the sign on the Jacobian-error
  term (since in Section 6.2.2, $f(z, t) = \tilde{f}(t) - A z$ has $\nabla_u f = -A$ and
  $\tilde{f}(t_c) = f(U(t_c), t_c) + A U(t_c)$). The Taylor-consistent denominator around $U(t_c)$
  is $-\psi \cdot f(U(t_c), t_c) - (\nabla_u f(U(t_c), t_c))^\top \psi \cdot e(t_c)$.
- **Formalization & counterexample**:
  - Repaired theorem & discrepancy witness: `Papers.arxiv_2206_02905.nsqoiDenominator` gives the
    Taylor-consistent denominator used in `nsqoi_leading_estimate_error_eq`, while
    `Papers.arxiv_2206_02905.nsqoi_nonlinear_denominator_discrepancy` (and its Lorenz-system
    specialization in `Papers/arxiv_2206_02905/ODEExamples.lean`) exhibits explicit nonlinear ODE
    states where the printed nonlinear denominator formula disagrees with the exact first-order
    Taylor denominator even at $e(t_c) = 0$.
