# A Deep Double Ritz Method (D²RM) for Solving Partial Differential Equations Using Neural Networks

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record three minor statement discrepancies encountered while formalizing the staged LaTeX source of Carlos Uriarte, David Pardo, Ignacio Muga, and Judit Muñoz-Matute, *A Deep Double Ritz Method (D²RM) for solving Partial Differential Equations using Neural Networks* (`arXiv:2211.03627v3`, `main.tex`; *Computer Methods in Applied Mechanics and Engineering* 405 (2023), 115892). Each item cites the exact location in `main.tex`, exhibits a Lean 4 counterexample in `namespace Papers.arxiv_2211_03627` on the paper's genuine carriers satisfying all standing assumptions, and points to the amended statement proved under standard Lean axioms.

---

### 1. Test-Space Norm in the Ultraweak / Adjoint Ritz Reduction

- **Source location**: Section 2.4, item (c) (*Ultraweak formulation* and `\label{adjoint_minimization}`), `main.tex`, lines 263–268 (`arXiv:2211.03627v3`).
- **Source statement**: For the adjoint operator $A' : \mathcal{D}(A') \to L^2(\Omega)$ with $b(u, v) := (u, A'v)_{L^2(\Omega)}$, $\mathbb{U} := L^2(\Omega)$, and $\mathbb{V} := \mathcal{D}(A')$ *"endowed with the graph norm"*, item (c) states that $A'Tu = u$ for all $u \in \mathbb{U}$ and that the optimal test function solves
  $$Tu^* = \arg\min_{v \in \mathbb{V}} \mathcal{F}'(v), \qquad \mathcal{F}'(v) := \frac{1}{2}\lVert A'v\rVert_{L^2(\Omega)}^2 - l(v),$$
  recovering $u^* = A'Tu^*$.
- **Note**: Defining $T = R_{\mathbb{V}}^{-1} B$ requires $(Tu, v)_{\mathbb{V}} = (u, A'v)_{L^2(\Omega)}$ for all $v \in \mathbb{V}$. Under either the operator graph inner product $(v_1, v_2)_{\mathbb{V}} = (v_1, v_2)_{L^2(\Omega)} + (A'v_1, A'v_2)_{L^2(\Omega)}$ or the full $H^2$ Sobolev graph inner product on $\mathcal{D}(A') = H^2(0, 1) \cap H_0^1(0, 1)$ for $A' = -d^2/dx^2$, there is an extra lower-order $L^2$ inner-product term $(Tu, v)_{L^2}$, so $Tu$ solves $(I + A A')Tu = Au$ rather than $A'Tu = u$, and $\mathcal{F}'(v)$ (whose quadratic term is $\frac{1}{2}\lVert A'v\rVert_{L^2}^2$, not $\frac{1}{2}\lVert v\rVert_{\mathbb{V}}^2$) is minimized by $(A')^{-1} u^*$ rather than $Tu^*$. Notice that Example 1, item 3 (`main.tex`, line 284) and Section 5.4 (`main.tex`, line 928) implicitly use the homogeneous adjoint-operator inner product $(v_1, v_2)_{\mathbb{V}} := (A'v_1, A'v_2)_{L^2(\Omega)}$, under which the identities hold (provided $A'$ has dense range).
- **Lean counterexamples**:
  - `Papers.arxiv_2211_03627.erratum1_dirichletH2_counterexample` (`Papers/arxiv_2211_03627/AdjointRitz.lean`): on $\mathbb{U} = L^2(0, 1)$ (`UnitIntervalL2`) and $\mathbb{V} = H^2(0, 1) \cap H_0^1(0, 1)$ equipped with the full $H^2$ Sobolev norm (`DirichletH2`), with $A' = -d^2/dx^2$ (`negSecondDerivL`), $u_0(x) = \sqrt{2}\sin(\pi x)$ (`dirichletSineL2 0`), and $l_0 = B u_0$, the ultraweak form satisfies trial inf–sup stability and adjoint nondegeneracy with exact solution $u_0$, yet $A'(Tu_0) \ne u_0$ and $Tu_0 \ne \arg\min_{v \in \mathbb{V}} \mathcal{F}'(v)$.
  - `Papers.arxiv_2211_03627.erratum1_dirichletH2OpGraph_counterexample` (`Papers/arxiv_2211_03627/AdjointRitz.lean`): establishes the identical refutation on $\mathbb{V} = H^2(0, 1) \cap H_0^1(0, 1)$ equipped with the exact operator graph inner product $\langle v_1, v_2\rangle_{L^2} + \langle -v_1'', -v_2''\rangle_{L^2}$ (`DirichletH2OpGraph`, isometric to `OperatorGraphHilbert negSecondDerivPMap`).
  - `Papers.arxiv_2211_03627.exists_isometry_not_denseRange_ultraweak_fails` (`Papers/arxiv_2211_03627/AdjointRitz.lean`): shows that even when $\langle v_1, v_2\rangle_{\mathbb{V}} = \langle A'v_1, A'v_2\rangle_{\mathbb{U}}$, dense range of $A'$ cannot be omitted.
- **Formalized statement**: When $\mathbb{V}$ is complete, $\langle v_1, v_2\rangle_{\mathbb{V}} = \langle A'v_1, A'v_2\rangle_{\mathbb{U}}$, and $A'$ has dense range (hence is surjective onto $\mathbb{U}$), `ultraweakBilin A'` is well-posed with inf–sup constant $1$, $A'(Tu) = u$ for all $u \in \mathbb{U}$, $Tu^*$ is the unique global minimizer of $\mathcal{F}'$ over $\mathbb{V}$, and $A'v^* = u^*$ recovers `pgSolution` (`Papers.arxiv_2211_03627.map_trialToTest_ultraweakBilin_of_inner_eq`, `Papers.arxiv_2211_03627.isMinOn_adjointRitzFunctional_iff`, `Papers.arxiv_2211_03627.pgSolution_eq_map_of_isMinOn_adjointRitzFunctional`, instantiated on `DirichletH2Lap` in `Papers.arxiv_2211_03627.ultraweakPoisson_adjointRitz_solution` and on `RightZeroH1` in `Papers.arxiv_2211_03627.postProcess_isMinOn_adjointRitzFunctional_convection`).

---

### 2. One-Based Midpoint Indexing in Algorithm 2

- **Source location**: Section 3.2, Algorithm 2, `main.tex`, lines 349–354 (`arXiv:2211.03627v3`).
- **Source statement**: Line 349 generates $N$ interior nodes $x_i \in (0, 1)$ for $1 \le i \le N$. Line 350 writes *"Sort $\{x_i : 1 \le i \le N\}$ so that $x_{i-1} < x_i$ for all $1 \le i \le N$"*, and line 352 defines
  $$m_0 := 0, \qquad m_i := (x_{i-1} + x_i)/2 \quad \text{for } 1 \le i \le N - 1, \qquad m_N := 1,$$
  followed by $\omega_i := m_i - m_{i-1}$ for $1 \le i \le N$.
- **Note**: Because the node set $\{x_i : 1 \le i \le N\}$ is $1$-indexed, $x_0$ is not among the generated nodes, and writing $m_i := (x_{i-1} + x_i)/2$ for $1 \le i \le N - 1$ shifts every interior midpoint left by one index: if $x_0 = 0$ is supplied as a boundary sentinel, then $m_1 = x_1 / 2 < x_1$ places the first node $x_1$ strictly outside its assigned panel $[m_0, m_1]$ for every $N \ge 2$, and no interface separates $x_{N-1}$ from $x_N$.
- **Lean counterexample**: `Papers.arxiv_2211_03627.literalPaperInterface_not_mem_first_panel` and `Papers.arxiv_2211_03627.erratum2_counterexample` (`Papers/arxiv_2211_03627/Quadrature.lean`): for $N = 2$ and sorted nodes $(x_1, x_2) = (1/3, 2/3) \in (0, 1)^2$, the literal formula places $x_1 = 1/3 \notin [0, 1/6]$ and yields quadrature value $11/18 \ne 1/2 = \int_0^1 t\,dt$ on the linear integrand $I(t) = t$.
- **Formalized statement**: Indexing the interior interfaces between consecutive sorted nodes as $m_i := (x_i + x_{i+1})/2$ for $1 \le i \le N - 1$ (0-based `Papers.arxiv_2211_03627.intermediateInterface`) guarantees strict panel interleaving $0 = m_0 < x_1 < m_1 < \dots < x_N < m_N = 1$, positive weights summing to $1$, exactness on `[1/3, 2/3]` for $I(t) = t$, $O(h)$ Lipschitz error bounds, and convergence on uniform interior nodes (`Papers.arxiv_2211_03627.node_mem_Ioo_intermediateInterface`, `Papers.arxiv_2211_03627.abs_integral_sub_intermediateQuad1D_le_of_lip`, `Papers.arxiv_2211_03627.tendsto_intermediateQuad1D_uniform_of_continuousOn`).

---

### 3. Optimal Test Function Formula in the Caption of Figure 16

- **Source location**: Section 5.5, Figure 16 caption, `main.tex`, line 1114 (`arXiv:2211.03627v3`).
- **Source statement**: For the 2D strong pure convection problem $(\partial_x + \partial_y)u = \frac{3\pi}{2}\sin(\frac{3\pi}{2}(x + y))$ on $\Omega = (0, 1)^2$ with inflow condition $u(x, 0) = u(0, y) = 0$ and exact solution $u^*(x, y) = \sin(3\pi x/2)\sin(3\pi y/2)$, the caption of Figure 16 writes the exact optimal test solution as
  $$Tu^* = \frac{3\pi}{2}\sin(3\pi x/2)\sin(3\pi y/2).$$
- **Note**: As stated in the body of Section 5.5 (`main.tex`, line 1086), in the strong variational formulation with $\mathbb{V} = L^2(\Omega)$ the trial-to-test operator $T$ is the PDE operator $\partial_x + \partial_y$. Applying $\partial_x + \partial_y$ to $u^*(x, y) = \sin(3\pi x/2)\sin(3\pi y/2)$ by the angle-addition identity gives
  $$Tu^*(x, y) = \frac{3\pi}{2}\sin\!\left(\frac{3\pi}{2}(x + y)\right),$$
  which differs from $\frac{3\pi}{2}\sin(3\pi x/2)\sin(3\pi y/2)$.
- **Lean counterexamples**:
  - `Papers.arxiv_2211_03627.erratum3_pointwise_counterexample` (`Papers/arxiv_2211_03627/Convection2D.lean`): at $(x, y) = (1/3, 1/3) \in (0, 1)^2$, the true optimal test function evaluates to $\frac{3\pi}{2}\sin(\pi) = 0$, whereas $\frac{3\pi}{2}\sin(\pi/2)\sin(\pi/2) = \frac{3\pi}{2} \ne 0$.
  - `Papers.arxiv_2211_03627.erratum3_l2_counterexample` (`Papers/arxiv_2211_03627/Convection2D.lean`): in the Hilbert test space $L^2((0, 1)^2)$ (`UnitSquareL2`), `trialToTest convection2DBilin (convection2DSol (3 / 2)) ≠ (3 * Real.pi / 2) • TransportInflowH1.valL (convection2DSol (3 / 2))`.
- **Formalized statement**: For every $k \in \mathbb{R}$, `trialToTest convection2DBilin (convection2DSol k) = convection2DRHSL2 k`, and at $k = 3/2$ the optimal test function equals $(x, y) \mapsto \frac{3\pi}{2}\sin(\frac{3\pi}{2}(x + y))$ almost everywhere on $(0, 1)^2$ (`Papers.arxiv_2211_03627.trialToTest_convection2DSol`, `Papers.arxiv_2211_03627.trialToTest_convection2DSol_three_halves_ae`).

## Source & Attribution

- **Title**: *A Deep Double Ritz Method (D$^2$RM) for solving Partial Differential Equations using Neural Networks*
- **Author(s)**: Carlos Uriarte, David Pardo, Ignacio Muga, Judit Muñoz-Matute
- **Copyright**: Copyright © 2022 Carlos Uriarte, David Pardo, Ignacio Muga, Judit Muñoz-Matute (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.03627 (`arXiv:2211.03627v3`, `arXiv:2211.03627v3`); DOI: https://doi.org/10.1016/j.cma.2023.115892; *Computer Methods in Applied Mechanics and Engineering* 405 (2023), 115892
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Mathematical Scope

- **Umbrella Module**: `Papers.arxiv_2211_03627` (`Papers/arxiv_2211_03627.lean`)
- **Namespace**: `Papers.arxiv_2211_03627`

This directory contains a Lean 4 formalization of the continuous variational theory, Generalized and Adjoint Ritz reductions, feedforward neural network discretizations, boundary-lifting and sequential composition operators, composite intermediate-point quadrature rules, exact 1D and 2D smooth and singular PDE benchmarks, and min–max instability theorems of `arXiv:2211.03627v3`.

Every declaration in `Papers.arxiv_2211_03627` is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, and zero `megatheorem`s.

### Scope Boundary

- **Formalized in full**:
  - **Sections 2.1–2.3 & Algorithm 1**: abstract Petrov–Galerkin variational and operator problems on real Hilbert spaces, Nečas–Babuška well-posedness under trial inf–sup stability and adjoint nondegeneracy, two-sided residual–error equivalence, unit-sphere dual-norm and saddle-point min–max characterizations, Riesz trial-to-test operator $T = R_{\mathbb{V}}^{-1} B$, SPD normal equations, traditional, generalized, and inner Ritz functionals ($\mathcal{F}$, $\mathcal{F}_T$, $\mathcal{L}_u$), exact quadratic energy identity $\mathcal{F}_T(u) - \mathcal{F}_T(u^*) = \frac{1}{2}\lVert Bu - l\rVert_{\mathbb{V}'}^2$, operator-set inner minimization over $\mathbb{M}$, and nested Double Ritz optimality and fixed-point equivalences.
  - **Appendix A (Propositions 1 and 2)**: uniqueness and closed-form trial-to-test expression $J(u) = T(u - u^*) / \lVert T(u - u^*)\rVert_{\mathbb{V}}$ for unit-sphere residual maximizers away from $u^*$, non-uniqueness in the limit at $u^*$, antipodal reflection jump $\lVert J(u_1) - J(2u^* - u_1)\rVert_{\mathbb{V}} = 2$, and failure of both global and punctured-ball Lipschitz continuity around $u^*$ whenever $\mathbb{U}$ is nontrivial (together with a subsingleton sharpness counterexample).
  - **Section 2.4 & Example 1**: Traditional Ritz ($\mathbb{V} = \mathbb{U}$, $T = \mathrm{id}$), Strong ($b(u, v) = (Au, v)_{L^2}$, $T = A$, including closed partial-operator graph Hilbert spaces), and Ultraweak / Adjoint Ritz ($b(u, v) = (u, A'v)_{L^2}$, $\mathcal{F}'(v) = \frac{1}{2}\lVert A'v\rVert_{L^2}^2 - l(v)$, post-processing $u^* = A'Tu^*$) specializations, plus all three 1D Dirichlet Poisson formulations on $H^2(0, 1) \cap H_0^1(0, 1)$, $H_0^1(0, 1)$, and $L^2(0, 1)$ with integration-by-parts derivations and $L^2(0, 1)$ solution agreement.
  - **Sections 3.1–3.3, Figures 2–4 & Table 1**: fully connected feedforward architectures and $\tanh$ realizations (`NeuralNetwork.ANN`), strongly imposed boundary lifts $u_D + D \cdot u_{\mathrm{NN}}$ and sequential D²RM trial-to-test compositions $v_D + D_{\mathbb{V}} \cdot (\tau_{\mathrm{NN}} \circ u)$ into genuine Sobolev spaces ($H_0^1(0, 1)$, $H^2(0, 1) \cap H_0^1(0, 1)$, $H_{0)}^1(0, 1)$, and the 2D inflow-zero convection graph space), Table 1 WAN, GDRM, and D²RM optimization formulations (with Céa-type quasi-optimality and D²RM perturbation bounds), Algorithm 2 composite intermediate-point quadrature in 1D and 2D with $O(h)$ Lipschitz error bounds and uniform-grid convergence, and convergence of quadrature-sampled neural network losses to the continuous Ritz functionals.
  - **Sections 5.1–5.5 (Exact PDE benchmarks)**:
    - *Section 5.1*: 1D Poisson with $f = -2$, exact solution $u^*(x) = x(x - 1)$, Footnote 2 energy norm $\lVert u^*\rVert_{\mathbb{U}} = \sqrt{3}/3$, and optimal Ritz value $-1/6$.
    - *Section 5.2*: parametric family $u_\alpha^*(x) = x^\alpha(x - 1)$, sharp Sobolev membership equivalence $u_\alpha^* \in H_0^1(0, 1) \iff \alpha > 1/2$, closed-form energy norm $\lVert u_\alpha^*\rVert_{\mathbb{U}}^2 = \frac{\alpha}{(2\alpha - 1)(2\alpha + 1)}$, smooth polynomial regime ($\alpha \in \mathbb{N}_{\ge 1}$, including $\alpha \in \{2, 5, 10\}$), and singular regime ($1/2 < \alpha < 1$) with $(u_\alpha^*)'(x) \to -\infty$ as $x \to 0^+$, $u_\alpha^* \notin H^2(0, 1)$, distributional forcing outside $L^2(0, 1)$, and exact rational optimal Ritz values $-15/22$, $-35/96$, and $-10/39$ at $\alpha \in \{0.6, 0.7, 0.8\}$.
    - *Section 5.3*: 1D Poisson with Dirac delta source $l = 4\delta_{1/2} \in H^{-1}(0, 1) \setminus L^2(0, 1)$, piecewise-linear corner solution $u^*$, norm $\lVert u^*\rVert_{\mathbb{U}} = 2$, optimal continuous Ritz loss $-2$, non-membership in $H^2(0, 1)$, and strict Ritz gap on smooth $\tanh$ network lifts.
    - *Section 5.4*: 1D ultraweak convection $u' = \delta_{1/2}$ on $L^2(0, 1) \times H_{0)}^1(0, 1)$, integral trial-to-test formula $(Tu)(x) = \int_x^1 u(s)\,ds$, Heaviside step solution $u^*$, optimal test function $Tu^*$, norms $\sqrt{2}/2$, Table 5 relative-error equality $\lVert A'v - u^*\rVert_{L^2}/\lVert u^*\rVert_{L^2} = \lVert v - Tu^*\rVert_{\mathbb{V}}/\lVert Tu^*\rVert_{\mathbb{V}}$, and $(\mathrm{DRM})'$ / D²RM characterizations.
    - *Section 5.5*: 2D pure convection $(\partial_x + \partial_y)u = k\pi\sin(k\pi(x + y))$ on $(0, 1)^2$ in strong form on the complete inflow-zero graph Hilbert space `TransportInflowH1` (with $(2 - x - y)$ multiplier Poincaré inequality $\lVert u\rVert_{L^2} \le 2\lVert(\partial_x + \partial_y)u\rVert_{L^2}$, characteristic surjectivity, and inf–sup constant $1/\sqrt{5}$), exact solution $u^*(x, y) = \sin(3\pi x/2)\sin(3\pi y/2)$ at $k = 3/2$, and exact optimal test function $Tu^*(x, y) = \frac{3\pi}{2}\sin(\frac{3\pi}{2}(x + y))$.
- **Outside deductive scope**:
  - Heuristic Adam hyperparameter settings (Section 3.4), TensorFlow 2 / Keras graph-mode callback engineering (Sections 4.1 and 4.3), and empirical floating-point training-progress numbers/plots in Tables 2–6 and Figures 5–16. As explicitly noted in Section 1 of the paper (`main.tex`, line 150), non-convex parameter-space training convergence of neural network optimizers is not proved in the source paper.

## Section-to-Module Mapping

All declarations below reside in `namespace Papers.arxiv_2211_03627`:

| Paper Section | Lean Module | Principal Declarations |
|:--- |:--- |:--- |
| Sections 2.1–2.3, Algorithm 1 | `Papers/arxiv_2211_03627/DoubleRitz.lean` | `pgSolution`, `residual_error_relation`, `saddleJ`, `trialToTest`, `genRitzFunctional`, `innerRitzFunctional`, `doubleRitz_nested_optimality_iff`, `doubleRitz_fixedPoint_iff` |
| Appendix A (Propositions 1–2) | `Papers/arxiv_2211_03627/MinMaxInstability.lean` | `residualRieszRep`, `testMaximizer`, `testMaximizer_unique_and_eq_trialToTest`, `exists_ne_sphere_maximizers_pgSolution`, `not_exists_pos_lipschitz_testMaximizer`, `not_lipschitzOnWith_ball_punctured_testMaximizer` |
| 1D Dirichlet Sobolev spaces | `Papers/arxiv_2211_03627/DirichletSpaces1D.lean` | `DirichletH10`, `diracHalfH10`, `not_exists_dirichletH10Forcing_eq_diracHalfH10`, `DirichletH2`, `negSecondDerivCLE`, `DirichletH2Lap`, `negSecondDerivLIso`, `inner_negSecondDerivL_value_eq_inner_dirichletH10` |
| 1D outflow-zero Sobolev space | `Papers/arxiv_2211_03627/RightZeroSpace1D.lean` | `RightZeroH1`, `invNegDerivRightZero`, `negDerivRightZero`, `rightZeroH1EvalAt`, `diracHalfRightZeroH1` |
| 2D inflow-zero convection space | `Papers/arxiv_2211_03627/TwoDimTransportSpace.lean` | `UnitSquare`, `UnitSquareL2`, `TransportInflowH1`, `TransportInflowH1.hasWeakLineDerivOn`, `TransportInflowH1.norm_valL_le_two_mul_norm_advL`, `TransportInflowH1.surjective_advL` |
| Section 2.4(a)–(b) | `Papers/arxiv_2211_03627/GeneralizedRitz.lean` | `BilinEnergySpace`, `strongBilin`, `OperatorGraphHilbert`, `DirichletH2OpGraph`, `strongPoisson_pgSolution_eq`, `strongPoissonOpGraph_pgSolution_eq` |
| Section 2.4(c), Note 1 & Example 1(3) | `Papers/arxiv_2211_03627/AdjointRitz.lean` | `ultraweakBilin`, `adjointRitzFunctional`, `map_trialToTest_ultraweakBilin_of_inner_eq`, `erratum1_dirichletH2_counterexample`, `erratum1_dirichletH2OpGraph_counterexample`, `poisson1D_strong_weak_ultraweak_agree` |
| Section 3.2, Algorithm 2 & Note 2 | `Papers/arxiv_2211_03627/Quadrature.lean` | `intermediateInterface`, `intermediateWeight`, `intermediateQuad1D`, `abs_integral_sub_intermediateQuad1D_le_of_lip`, `intermediateQuad2D`, `abs_setIntegral_sub_intermediateQuad2D_le_of_lip`, `tendsto_intermediateQuad1D_uniform_of_continuousOn`, `erratum2_counterexample` |
| Section 3.1, Figures 2–4 & Table 1 | `Papers/arxiv_2211_03627/NeuralNetworkDiscretization.lean` | `annParamsWithDims`, `annScalarRealize1D`, `annScalarRealize2D`, `boundaryLiftAnsatz`, `annToDirichletH10`, `annToDirichletH2`, `annToRightZeroH1`, `annToTransportInflowH1`, `annComposeToDirichletH10`, `annComposeToRightZeroH1`, `wanNormalizedJ`, `gdrm_quasi_optimality`, `abs_ritzFunctional_sub_genRitzFunctional_le` |
| Section 3.3 quadrature losses | `Papers/arxiv_2211_03627/QuadratureLosses.lean` | `dirichletWeakBilin`, `dirichletStrongBilin`, `transportStrongBilin`, `quadRitzLoss1D`, `quadGenRitzLoss1D`, `quadSaddleLoss1D`, `quadGenRitzLoss2D`, `tendsto_quadRitzLoss1D_uniform`, `tendsto_quadGenRitzLoss2D_uniform`, `nnDiscretization_nonvacuity_witness` |
| Example 1 & Sections 5.1–5.2 | `Papers/arxiv_2211_03627/PoissonBenchmarks1D.lean` | `poisson1D_three_formulations_summary`, `quadraticPoissonH10`, `norm_quadraticPoissonH10`, `powerPoissonH10`, `exists_dirichletH10_ae_eq_powerPoissonFun_iff`, `norm_sq_powerPoissonH10`, `tendsto_powerPoissonDerivFun_atBot`, `ritzFunctional_powerPoissonH10_three_fifths`, `ritzFunctional_powerPoissonH10_seven_tenths`, `ritzFunctional_powerPoissonH10_four_fifths` |
| Sections 5.3–5.4 | `Papers/arxiv_2211_03627/DiracBenchmarks1D.lean` | `fourDiracHalfH10`, `cornerSolH10`, `pgSolution_fourDiracHalfH10`, `ritzFunctional_fourDiracHalfH10_cornerSolH10`, `not_exists_dirichletH2_eq_cornerSolH10`, `ultraweakConvectionBilin`, `advectionStepL2`, `relError_negDerivRightZero_eq`, `postProcess_isMinOn_adjointRitzFunctional_convection` |
| Section 5.5 & Note 3 | `Papers/arxiv_2211_03627/Convection2D.lean` | `convection2DBilin`, `convection2DSol`, `convection2DRHS`, `pgSolution_convection2DRHS`, `trialToTest_convection2DSol_three_halves_ae`, `erratum3_pointwise_counterexample`, `erratum3_l2_counterexample` |
