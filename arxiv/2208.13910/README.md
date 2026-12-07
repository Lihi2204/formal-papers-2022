# Numerical Optimization of the Dirichlet Boundary Condition in the Phase Field Model

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the mathematical model, adjoint PDE derivations, symmetry arguments, and numerical discretization/quadrature analysis from Aleš Wodecki, Pavel Strachota, Tomáš Oberhuber, Kateřina Škardová, and Monika Balázsová (*Numerical Optimization of the Dirichlet Boundary Condition in the Phase Field Model with an Application to Pure Substance Solidification*).

## Formalization Notes

Formalized against `PF-Adjoint1.tex` (`arXiv:2208.13910v1`, `NOTICE` publication date `2022-08-29`, `arXiv ID: 2208.13910`, DOI `10.1016/j.camwa.2023.06.007`). Both discrepancies below are compiled-source equations where the printed formula diverges from the preceding definitions under the paper's standing hypotheses; each is paired with a compiling counterexample and a repaired formalization.

---

### 1. Sigmoid-Limited Adjoint Equation Coefficient ( and `h(\tilde{z}, z)`)

- **Source location**: `PF-Adjoint1.tex`, Section 3, eq.  and the unnumbered display defining $h(\tilde{z}, z)$ (lines 669–676).
- **Stated form**: For the alternative reaction term  (line 641),
  $$f_0(y, \tilde{y}; \xi) = 2\tilde{y}(1 - \tilde{y})\!\left(\tilde{y} - \frac{1}{2} + \xi\beta\frac{1}{2}\Sigma(\tilde{y}; \varepsilon_0, \varepsilon_1)(y_{\mathrm{mt}} - y)\right),$$
  the time-reversed adjoint equation  writes
  $$\gamma\xi^2 q_t = \xi^2 \Delta q + H p_t - 3\tilde{z}^2 q + 3\tilde{z} q - \frac{1}{2} q - q\, h(\tilde{z}, z),$$
  with
  $$h(\tilde{z}, z) = \beta(z - y_{\mathrm{mt}})\bigl(\Sigma(\tilde{z};\varepsilon_0,\varepsilon_1) + \tilde{z}\Sigma'(\tilde{z};\varepsilon_0,\varepsilon_1) - 2\tilde{z}\Sigma(\tilde{z};\varepsilon_0,\varepsilon_1) - \tilde{z}^2\Sigma'(\tilde{z};\varepsilon_0,\varepsilon_1)\bigr).$$
- **Note**: Expanding $f_0(y, \tilde{y}; \xi) = 2\tilde{y}(1-\tilde{y})(\tilde{y}-\frac{1}{2}) + \beta\xi(\tilde{y}-\tilde{y}^2)\Sigma(\tilde{y};\varepsilon_0,\varepsilon_1)(y_{\mathrm{mt}} - y)$ and differentiating $-f_0$ with respect to $\tilde{y}$ yields:
  1. a factor of $2$ on the cubic double-well derivative, giving $6\tilde{z}^2 - 6\tilde{z} + 1$ (so the linear-in-$q$ double-well contribution to $\gamma\xi^2 q_t$ is $-6\tilde{z}^2 q + 6\tilde{z} q - q$, rather than $-3\tilde{z}^2 q + 3\tilde{z} q - \frac{1}{2} q$), and
  2. an additional factor of $\xi$ inside $h(\tilde{z}, z)$, giving $\beta\xi(z - y_{\mathrm{mt}})(\Sigma + \tilde{z}\Sigma' - 2\tilde{z}\Sigma - \tilde{z}^2\Sigma')$.
  (By contrast, the coefficient of $q$ in , line 664, correctly retains the factor $\beta\xi$.)
- **Counterexamples**:
  - *Algebraic discrepancy* (`SigmoidReaction.lean`): [`paperSigmoidReactionTildeNegDeriv_ne_exact`](Papers/arxiv_2208_13910/SigmoidReaction.lean#L481-L492) proves `paperSigmoidReactionTildeNegDeriv ≠ sigmoidReactionTildeNegDeriv` both at physical parameters ($\beta = 2, \xi = 1/2, y_{\mathrm{mt}} = 1/2, \varepsilon_0 = 0, \varepsilon_1 = 1/5, y = 1, \tilde{y} = 1$) and even at $\xi = 1, y = y_{\mathrm{mt}}$ because of the missing factor of $2$.
  - *Smooth 1D PDE counterexample* (`PhaseField1DAndErrata.lean`): [`paperSigmoidAdjoint1D_counterexample`](Papers/arxiv_2208_13910/PhaseField1DAndErrata.lean#L1140-L1286) exhibits an explicit $C^\infty$ state solution $(y, \tilde{y}) = (0, 1)$ on $[0, 1] \times [0, 1]$ with $H = 1, \gamma = 1, \beta = 4, \xi = 1/4, y_{\mathrm{mt}} = 1/2, \varepsilon_0 = 0, \varepsilon_1 = 1/5$ and an exact $C^\infty$ solution $(p_1, q_1)$ of the stated backward system [`IsPaperSigmoidBackwardAdjoint1D`](Papers/arxiv_2208_13910/PhaseField1DAndErrata.lean#L812-L829) — namely $p_1 = 0$ and $q_1(t, x) = \exp((\pi^2 + 40)(t - 1))\sin(\pi x)$ for target $\tilde{y}_f(x) = 1 + \frac{1}{16}\sin(\pi x)$ — satisfying all canonical initial/boundary multiplier relations [`IsAdjointBoundaryInitialVars1D`](Papers/arxiv_2208_13910/PhaseField1DAndErrata.lean#L627-L634), yet for which the exact directional state derivative `phaseFieldLagrangianStateDeriv1D` along the smooth admissible variation $(v, \hat{v}) = (0, q_1)$ is strictly negative ($< 0$, hence fails to vanish).
- **Formalized statement**: [`sigmoidReactionTildeNegDeriv`](Papers/arxiv_2208_13910/SigmoidReaction.lean#L417-L421), [`hasDerivAt_neg_sigmoidReaction_ytilde`](Papers/arxiv_2208_13910/SigmoidReaction.lean#L442-L466), [`IsSigmoidBackwardAdjoint`](Papers/arxiv_2208_13910/PhaseFieldAdjoint.lean#L656-L661), [`IsSigmoidForwardAdjoint`](Papers/arxiv_2208_13910/PhaseFieldAdjoint.lean#L682-L689), [`phaseFieldLagrangianStateDeriv_eq_zero_of_sigmoidForwardAdjoint`](Papers/arxiv_2208_13910/ReducedGradient.lean#L470-L500), [`hasDerivAt_reducedPhaseFieldCost_of_sigmoidForwardAdjoint`](Papers/arxiv_2208_13910/ReducedGradient.lean#L922-L988), and [`repairedSigmoidAdjoint1D_annihilates`](Papers/arxiv_2208_13910/PhaseField1DAndErrata.lean#L1293-L1366) prove exact annihilation of the Lagrangian state derivative and the resulting reduced boundary gradient formula under standard Lean axioms. (`IsPaperSigmoidBackwardAdjoint` and `IsPaperSigmoidForwardAdjoint` retain the stated equations for reference.)

---

### 2. Boundary Time-Layer Cutoff Weights in Basis-Indicator Quadrature

- **Source location**: `PF-Adjoint1.tex`, Section 4.2, eq.  (lines 849–855; cf. cell definitions `M_{k,i,0}` at lines 821–829 and time-step definition at line 783).
- **Stated form**: For the piecewise-constant boundary interpolation operator $S_\Pi$ and unit basis mesh function $e_{k,i,j}$, eq.  states without restricting the time index $k$ that
  $$\int_0^T \int_{\partial\Omega} (S_\Pi p_{3,h})(S_\Pi e_{k,i,j})\,\mathrm{d}S\,\mathrm{d}t = \begin{cases} (p_{3,h})_{k,i,j}\,\Delta t\,\Delta x_1 & \text{if } j \in \{1, N_{x_2}-1\}, \\ (p_{3,h})_{k,i,j}\,\Delta t\,\Delta x_2 & \text{if } i \in \{1, N_{x_1}-1\}. \end{cases}$$
- **Note**: Because the boundary interpolation cells $M_{k,i,0}$ (lines 821–824) are clipped to $(0, T) \times (0, L_{x_1})$ (and analogously on the other three edges), the time interval at $k = 0$ — and at the upper boundary time layer ($k = N_t - 1$ for $0$-indexed $N_t$ layers with $\Delta t = T / (N_t - 1)$ per line 783, corresponding to the cut-off noted at line 828) — has length $\Delta t / 2$ rather than $\Delta t$. Thus the exact integral equals $\frac{1}{2}(p_{3,h})_{k,i,j}\Delta t\,\Delta x_1$ (or $\Delta t\,\Delta x_2$) at boundary time levels with interior spatial indices, and carries factor $\frac{1}{4}$ at spatio-temporal corners, whenever $(p_{3,h})_{k,i,j} \ne 0$. (In addition, lines 823 and 828 contain minor index/subscript notation slips — writing `\Delta x` for `\Delta x_1` and endpoint labels `N_t, N_x` vs `0..N_t-1` — and lines 851–852 index `p_{3,h}` at the interior-adjacent coordinates `j ∈ {1, N_{x_2}-1}` and `i ∈ {1, N_{x_1}-1}` arising from the homogeneous Dirichlet reduction explained at lines 856–861.)
- **Counterexamples**: `BoundaryQuadrature.lean` proves [`integral_edgeStepInterp_basisMesh_timeBoundary_ne`](Papers/arxiv_2208_13910/BoundaryQuadrature.lean#L413-L427) (factor $1/2$ at $k_0 \in \{0, N_t - 1\}$ with interior $1 \le i_0 \le N_x - 2$), [`integral_edgeStepInterp_basisMesh_corner_ne`](Papers/arxiv_2208_13910/BoundaryQuadrature.lean#L431-L446) (factor $1/4$ at spatio-temporal corners), and the explicit numerical specialization [`edgeStepInterp_timeBoundary_counterexample`](Papers/arxiv_2208_13910/BoundaryQuadrature.lean#L452-L472) on $[0, 1] \times [0, 1]$ with $N_t = 3, N_x = 3, k_0 = 0, i_0 = 1$, and $f \equiv 1$, where the exact integral equals $\frac{1}{2}\Delta t\,\Delta x = \frac{1}{8} \ne \frac{1}{4} = \Delta t\,\Delta x$.
- **Formalized statement**: [`integral_edgeStepInterp_basisMesh`](Papers/arxiv_2208_13910/BoundaryQuadrature.lean#L361-L373) gives the exact general weight `cellWidth T N_t k₀ * cellWidth L N_x i₀`, [`integral_edgeStepInterp_basisMesh_interior`](Papers/arxiv_2208_13910/BoundaryQuadrature.lean#L377-L386) confirms the un-halved formula on strictly interior nodes ($1 \le k_0 \le N_t - 2$ and $1 \le i_0 \le N_x - 2$), and [`abs_boundaryInterpInnerProd_sub_approxBoundaryQuad_le`](Papers/arxiv_2208_13910/BoundaryQuadrature.lean#L654-L670) with [`tendsto_boundaryInterpInnerProd_sub_approxBoundaryQuad`](Papers/arxiv_2208_13910/BoundaryQuadrature.lean#L674-L702) prove the $O(\Delta t + \Delta x_1 + \Delta x_2)$ bound and $N_t, N_{x_1}, N_{x_2} \to \infty$ convergence of the corner-omitting quadrature rule .

## Source & Attribution

- **Title**: *Numerical Optimization of the Dirichlet Boundary Condition in the Phase Field Model with an Application to Pure Substance Solidification*
- **Author(s)**: Aleš Wodecki, Pavel Strachota, Tomáš Oberhuber, Kateřina Škardová, Monika Balázsová
- **Copyright**: Copyright © 2022 Aleš Wodecki, Pavel Strachota, Tomáš Oberhuber, Kateřina Škardová, Monika Balázsová (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.13910 (`arXiv:2208.13910v1`, `PF-Adjoint1.tex`, `NOTICE` publication date `2022-08-29`, `arXiv ID: 2208.13910`); DOI: https://doi.org/10.1016/j.camwa.2023.06.007; Elsevier Mathematics Journals (Rank #180)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, and theorems in [`Papers/arxiv_2208_13910.lean`](Papers/arxiv_2208_13910/) are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, no extra axioms, and no external `megatheorem`s.

- **Formalized mathematical content (Sections 2–4 and Section 5 theory)**:
  - **Section 2 & Section 4.1 (`AbstractAdjoint.lean`)**: Banach/Hilbert state residual `e(y, u) = 0`, reduced cost `Jhat(u) = J(S u, u)`, Lagrangian Fréchet derivatives, chain rule, adjoint elimination of `S'(u)`, first-order KKT optimality conditions, fixed-point characterization of gradient descent, and a non-vacuity bridge to `OptimalControl.trackingCost` and `OptimalControl.skewPlanarOp`.
  - **Section 3 & Section 5 (`ReactionTerms.lean`, `SigmoidReaction.lean`, `PhaseFieldSpaceTime.lean`, `PhaseFieldLagrangian.lean`, `PhaseFieldAdjoint.lean`, `ReducedGradient.lean`, `PhaseField1DAndErrata.lean`)**:
    - Linear Allen–Cahn cubic reaction `f₀` and sharp three-root physicality equivalence `β ξ (y - y_mt) ∈ (-√3 / 36, √3 / 36)`.
    - Piecewise-cubic `C¹` monotone sigmoid limiter `Σ`, three-root persistence under arbitrary undercooling `y ≤ y_mt`, and exact partial derivatives of `sigmoidReaction`.
    - Solid/liquid subdomains and phase interface, Green's second identity (`n ≥ 2` on `TauCeti.PDE.IsSmoothBoundedDomain` and 1D intervals), `C^{1,2}` space-time integration by parts, strong-form state residuals `stateOp1`..`stateOp6`, directional state and control variations, backward and time-reversed (`t ↦ T - t`) adjoint PDE systems, adjoint annihilation `L_{(y, ytilde)} = 0`, linearized state sensitivity, reduced boundary gradient, 1D specialization, genuine `n = 2` non-vacuity on `unitBall2D`, and the 1D `tanh` diffuse-interface profile with `ξ → 0⁺` sharp-interface limits and stationary Allen–Cahn ODE.
  - **Section 5.1.2 (`ReflectionSymmetry.lean`)**: 1D spatial reflection invariance `x ↦ L - x`, coupled `L²`-energy Grönwall uniqueness for forward and adjoint `C^{1,2}` solutions, compact Lipschitz bound for `linearReaction`, outward boundary flux symmetry `-p₁_x(t, 0) = p₁_x(t, L)`, and symmetry preservation under gradient descent.
  - **Section 4.2 (`FiniteDifferenceScheme.lean`, `BoundaryQuadrature.lean`)**: uniform time/space mesh steps, explicit forward Euler time quotient and 2D five-point centered Laplacian (bridged to `NumericalAnalysis.evenCenteredDiff` and `truncatedArsinhLaplacian1D`), quantitative Lagrange remainder bounds `O(Δt)` and `O(Δx₁² + Δx₂²)`, discrete Green identities, interior reductions of discrete boundary normal fluxes, piecewise-constant boundary interpolation `S_Π`, basis-indicator integrals, and `O(Δt + Δx₁ + Δx₂)` boundary quadrature convergence.
- **Empirical computational boundary (Section 5)**: Numerical MATLAB/C++ PDE solver executions, visualization figures (Figures 1–16), simulation parameter/error outputs (Tables 1–4), and single-core CPU runtime measurements (Table 5) are empirical experiments rather than mathematical theorems and are not executed in Lean.
- **Source discrepancies**: Two statement discrepancies in `PF-Adjoint1.tex` ( and ) are documented with compiling counterexamples and exact amended theorems in `## Formalization Notes`.

## Module Map

| File | Description |
|:--- |:--- |
| [`Papers/arxiv_2208_13910.lean`](Papers/arxiv_2208_13910/) | Public umbrella module re-exporting all 11 paper modules inside `Papers.arxiv_2208_13910` |
| [`AbstractAdjoint.lean`](Papers/arxiv_2208_13910/AbstractAdjoint.lean) | Section 2 & 4.1 abstract Lagrangian, chain rule, adjoint elimination, KKT conditions, GD step |
| [`ReactionTerms.lean`](Papers/arxiv_2208_13910/ReactionTerms.lean) | Section 3 linear reaction & three-root physicality; Section 5 `tanh` diffuse-interface profile & ODE |
| [`SigmoidReaction.lean`](Papers/arxiv_2208_13910/SigmoidReaction.lean) | Section 3 `C¹` sigmoid limiter `Σ`, arbitrary-undercooling physicality, exact partials, algebraic discrepancy |
| [`PhaseFieldSpaceTime.lean`](Papers/arxiv_2208_13910/PhaseFieldSpaceTime.lean) | Section 3 phase subdomains, Green's second identity (`n ≥ 2` and 1D), `C^{1,2}` space-time IBP |
| [`PhaseFieldLagrangian.lean`](Papers/arxiv_2208_13910/PhaseFieldLagrangian.lean) | Section 3 state operators `stateOp1`..`stateOp6`, cost, Lagrangian, directional state/control derivatives |
| [`PhaseFieldAdjoint.lean`](Papers/arxiv_2208_13910/PhaseFieldAdjoint.lean) | Section 3 IBP expansion of `L_{(y, ytilde)}`, backward & time-reversed forward adjoint PDE systems |
| [`ReducedGradient.lean`](Papers/arxiv_2208_13910/ReducedGradient.lean) | Section 3 auxiliary variables `p₂..q₃`, adjoint annihilation, sensitivity PDE, reduced gradient |
| [`ReflectionSymmetry.lean`](Papers/arxiv_2208_13910/ReflectionSymmetry.lean) | Section 5.1.2 reflection symmetry `x ↦ L - x`, `L²`-energy uniqueness, flux & GD symmetry |
| [`PhaseField1DAndErrata.lean`](Papers/arxiv_2208_13910/PhaseField1DAndErrata.lean) | 1D Lagrangian/adjoint theory, smooth 1D PDE counterexample & repair, `unitBall2D` non-vacuity witness |
| [`FiniteDifferenceScheme.lean`](Papers/arxiv_2208_13910/FiniteDifferenceScheme.lean) | Section 4.2 Euler & 2D centered FD operators, `O(Δt + Δx₁² + Δx₂²)` bounds, discrete Green, normal flux |
| [`BoundaryQuadrature.lean`](Papers/arxiv_2208_13910/BoundaryQuadrature.lean) | Section 4.2 `S_Π` cell geometry, exact product integrals, basis-indicator formalization note & convergence |

## Shared Library Foundations

The formalization builds directly on canonical upstream types and lemmas rather than redeveloping shared theory locally:

- `PaperLib.Optimization.Control.VariationalDiscretization` (`OptimalControl.trackingCost`, `reducedTrackingCost`, `reducedTrackingGrad`, `skewPlanarOp`, `witness_isReducedOptimalControl_skewPlanar`)
- `PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain` & `SmoothDomainGreen` (`TauCeti.PDE.IsSmoothBoundedDomain`, `surfaceMeasure`, `greenFirstIdentity`, `isSmoothBoundedDomain_ball`)
- `PaperLib.NumericalAnalysis.FiniteDifference.CenteredExpansion.Basic` & `Taylor` (`NumericalAnalysis.evenCenteredDiff`, `gridEvenDiffX`, `gridEvenDiffY`, `gridAxisEvenDiff`, `truncatedArsinhLaplacian1D`, `truncatedArsinhLaplacian1D_sub_deriv2_isBigO`)
- `TauCeti.Analysis.Calculus.Gradient` and `TauCeti.Analysis.InnerProductSpace.Laplacian.Basic` (`gradient`, `Laplacian.laplacian`)

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2208_13910'
lake exe axioms --module 'Papers.arxiv_2208_13910'
```
