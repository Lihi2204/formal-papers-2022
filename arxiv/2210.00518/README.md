# High Precision Differentiation Techniques for Data-Driven Solution of Nonlinear PDEs by Physics-Informed Neural Networks (`arXiv:2210.00518v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *High Precision Differentiation Techniques for Data-Driven Solution of Nonlinear PDEs by Physics-Informed Neural Networks*
- **Author**: Marat S. Mukhametzhanov
- **Copyright**: Copyright © 2022 Marat S. Mukhametzhanov (retained under the Creative Commons license; no separate copyright notice is supplied in the source LaTeX)
- **Source**: [https://arxiv.org/abs/2210.00518](https://arxiv.org/abs/2210.00518) (`arXiv:2210.00518v2`, 2022-10-02, `pde_diff.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source preprint and adapted formalization are provided as-is without warranties of any kind (see Section 5 of the [CC BY 4.0 legal code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This directory and its Lean 4 modules (`Papers/arxiv_2210_00518/*.lean` and `README.md`) constitute an AI-generated Lean 4 formalization adapted from the source preprint (with the formalization modules released under Apache-2.0). No endorsement by or affiliation with the original author is implied.

## Overview & Scope

This formalization establishes in Lean 4 (`v4.36.0`, `module` system) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) the mathematical foundations of Mukhametzhanov's
preprint (`arXiv:2210.00518v2`), built on `Mathlib`, `TauCeti`, and `PaperLib` (including
`PaperLib.RingTheory.TruncatedPolynomial`, `PaperLib.Analysis.Calculus.TaylorJet`,
`PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed`,
`PaperLib.NumericalAnalysis.Approximation`, and `PaperLib.Analysis.PDE.ViscousBurgers`):

- **Formalized mathematical content**: All algebraic infinitesimal and truncated power-series
  structures (Section 2), the recursive time-differentiation algorithm (Algorithm 1, Section 3) and
  its exactness and Taylor remainder theorems, the shifted NRMSE metric and exact Heat, Forced
  Diffusion, and Wave benchmark solutions (Section 4), and the 5-hidden-layer `tanh` PINN
  architectures, derivative- and Taylor-`PointSetBC`-augmented loss functionals, and PDE formulations
  for Burgers, Allen–Cahn, and Nonlinear Schrödinger equations (Sections 1 & 5) are formally
  verified. Empirical Python, TensorFlow, and DeepXDE floating-point measurements, stochastic
  Adam/L-BFGS training trajectories, and graphical plots in Tables 1–2 and Figures 1–4
  (Sections 4–5) are computational experiments rather than mathematical claims; the underlying PDEs,
  initial and boundary conditions, NRMSE/loss functionals, and exact Taylor/solution error bounds
  are proved.

## Section-to-Module Map

| Source section / equations | Module | Key declarations & results | Verdict |
| :--- | :--- | :--- | :--- |
| Sec. 1–2 (Eqs. (2)–(6), lines 51–100) | `InfinitesimalAlgebra.lean` | `grossToLeviCivita`, `multiAxisMonomial`, `multiAxisTotalOrder`, `tensorSeriesEquiv`, `tensorDivOfUnit`, `coeff_tensorDivOfUnit_succ`, `mulEpsPow`, `divEpsPowTrunc`, `rationalCancelExample`, `uncorrectedProductFormula_counterexample`, `repairedProductFormula` | `FAITHFUL` |
| Sec. 3.1–3.3 (Eqs. (7)–(13), Algorithm 1, lines 101–181) | `Algorithm.lean` | `IsFirstOrderPDESolutionOn`, `isFirstOrderPDESolutionOn_timeShift_iff`, `secondOrderPDESystemEquiv`, `coeff_firstOrderJet`, `coeff_secondOrderJet`, `secondStageRHS_coeff_zero_eq`, `secondStageRHS_coeff_one_eq`, `coeff_jetEvalRHS_ckJetIter_eq_of_le`, `printedThirdOrderJet_counterexample`, `repairedAlg1Deriv_eq_paperAlgDeriv`, `paperAlgJet`, `paperAlgDeriv` | `FAITHFUL` |
| Sec. 3.3 & Remarks 1–3 (lines 119, 156–188) | `AlgorithmRemarks.lean` | `paperAlg_recovers_timeDerivs`, `paperAlg_recovers_taylorJet`, `paperAlg_tensor_series_bridge`, `printedAlg1_heat_counterexample`, `incrementalSpatialDeriv_eq_ckSpatialDeriv`, `paperAlgTaylorEval`, `abs_sub_paperAlgTaylorEval_le`, `paperAlgDeriv_eq_factorial_mul_coeff`, `paperAlgDeriv_step_factorial_factor` | `FAITHFUL` |
| Sec. 4 (Eqs. (14)–(31), lines 191–361) | `Benchmarks.lean` | `paperNRMSE`, `heatExact`, `heatExact_paperAlg_recovers`, `heatExact_benchmark_params_err_bound`, `diffusionExact`, `diffusionExact_paperAlg_recovers`, `waveExact`, `waveExact_iteratedDeriv_time`, `waveExact_odd_iteratedDeriv_zero`, `waveExact_paperAlg_recovers`, `waveExact_bc_right_counterexample`, `waveExact_bc_right_iff` | `FAITHFUL` |
| Sec. 1 (lines 45–47), Sec. 3 (line 189) & Sec. 5 (lines 362–374) | `PINNLoss.lean` | `IsPaperPINNArch`, `IsPaperPINNArch.paramCount_eq` (`16897` / `16962`), `evalVecPINN`, `evalScalarPINN`, `contDiff_evalVecPINN`, `derivLoss`, `derivAugmentedPINNLoss`, `taylorPointSetGrid` (`500` pts), `taylorPointSetPINNLoss`, `taylorPointSetDataLoss_exact_le` | `FAITHFUL` |
| Sec. 5.1–5.2 (Eqs. (32)–(35), lines 375–459) | `PINNApplications.lean` | `burgersOp_eq_tauCeti_viscousBurgersResidual`, `burgersPINNLoss`, `burgersTaylorPINNLoss`, `burgers_paperAlgDeriv_one`, `burgers_paperAlgDeriv_two`, `woodBurgersSol_burgersOp_eq_zero`, `allenCahnOp`, `allenCahnIC_endpoint_value_eq`, `allenCahnIC_endpoint_deriv_ne`, `allenCahnPINNLoss`, `allenCahn_paperAlgDeriv_one` | `FAITHFUL` |
| Sec. 5.3 (Eqs. (36)–(37), lines 461–521; eqs./text 464–484, Fig. 4 485–521) | `SchrodingerPINN.lean` | `nlsComplexResidual`, `nlsRealRHS`, `nlsComplexResidual_eq_zero_iff_realSystem`, `nlsPINNLoss`, `nlsTaylorPINNLoss`, `nlsFieldTaylorPINNLoss_exact_le`, `nls_paperAlgDeriv_one`, `nlsStandingWave_solves_complexResidual` | `FAITHFUL` |

## Formalization Notes

Three minor source discrepancies in `pde_diff.tex` (`arXiv:2210.00518v2`, 2022-10-02) are formalized
with compiling counterexamples and sharp repaired theorems under standard Lean axioms, followed by
truncation, modeling, analytical, and typographical notes:

1. **Algorithm 1 spatial-derivative shift degree (`pde_diff.tex:172-173`, `arXiv:2210.00518v2`)**:
   In Algorithm 1, lines 172–173 add $u_i' \varepsilon^i, u_i'' \varepsilon^i$
   (`Papers.arxiv_2210_00518.printedAlg1UpdateDeriv`) instead of $\varepsilon^{i-1}$
   (`Papers.arxiv_2210_00518.repairedAlg1UpdateDeriv`), leaving the $\varepsilon^{i-1}$ coefficients
   of $u'$ and $u''$ equal to zero during the evaluation on line 174 (which line 175 also writes as
   $F(u_i, u_i', u_i'', h, X)$). On the Heat benchmark $U_t = 0.4\, U_{xx}$ with
   $g(x) = \sin(\pi x)$ at $x = 1/2$, `Papers.arxiv_2210_00518.printedAlg1_heat_counterexample`
   proves that `Papers.arxiv_2210_00518.printedAlg1Deriv` returns `0` at order $i = 2$, whereas
   `Papers.arxiv_2210_00518.repairedAlg1Deriv` and `Papers.arxiv_2210_00518.paperAlgDeriv`
   recover $(0.4 \pi^2)^2 \ne 0$ (`Papers.arxiv_2210_00518.repairedAlg1Deriv_eq_paperAlgDeriv`,
   `Papers.arxiv_2210_00518.paperAlg_recovers_timeDerivs`).
2. **Omitted infinitesimal factor $h^3$ in third-order approximation $u_3$ (`pde_diff.tex:152`, `arXiv:2210.00518v2`)**:
   In Section 3, the simplified display $u_3 = u_2 + \frac{1}{3!} \cdot 2! \cdot F_{2,2} \cdot h^3 = u_2 + \frac{1}{3} F_{2,2}$
   (`Papers.arxiv_2210_00518.printedThirdOrderJet`) drops the factor $h^3$ ($\varepsilon^3$). For
   $U_t = U$, $U(0, x) = 1$ and $K \ge 3$, `Papers.arxiv_2210_00518.printedThirdOrderJet_counterexample`
   shows that `printedThirdOrderJet` produces $\varepsilon^0$-coefficient `7 / 6 ≠ 1` and
   $\varepsilon^3$-coefficient `0 ≠ 1 / 6`, whereas `Papers.arxiv_2210_00518.repairedThirdOrderJet`
   coincides with stage `3` of `TaylorJet.ckJetIter`
   (`Papers.arxiv_2210_00518.repairedThirdOrderJet_eq_ckJetIter`).
3. **Wave equation right Dirichlet boundary condition for non-integer frequency $A$ (`pde_diff.tex:322-329`, `arXiv:2210.00518v2`)**:
   In Section 4.3, Eqs. (25)–(28), the closed-form wave function
   $U(t, x) = \sin(\pi x)\cos(C\pi t) + \sin(A\pi x)\cos(AC\pi t)$ satisfies $U_{tt} = C^2 U_{xx}$,
   the initial conditions, and $U(t, 0) = 0$ (`Papers.arxiv_2210_00518.waveExact_bc_left`) for all
   $A > 0, C > 0$, but $U(t, 1) = \sin(A\pi)\cos(AC\pi t)$ vanishes for all $t \ge 0$ if and only if
   $A \in \mathbb{Z}$ (`Papers.arxiv_2210_00518.waveExact_bc_right_iff`). For non-integer $A > 0$
   such as $A = 1/2$, `Papers.arxiv_2210_00518.waveExact_bc_right_counterexample` proves
   `waveExact C (1 / 2) (0, 1) = 1 ≠ 0`, whereas `Papers.arxiv_2210_00518.waveExact_bc_right_of_nat`
   verifies $U(t, 1) = 0$ for all $A \in \mathbb{N}$ (the numerical benchmark on line 358 sets $A = 1$).
4. **Truncated power-series multiplication display (`pde_diff.tex:94-95`, `arXiv:2210.00518v2`)**:
   In Section 2, line 94 displays the untruncated $(2n+1)$-entry product vector
   $[A_0\times B_0, A_0\times B_1 + A_1\times B_0, A_0\times B_2 + A_1\times B_1 + A_2\times B_0, \dots, A_n\times B_n]$
   ending at the degree-$2n$ term $A_n \times B_n$ (`Papers.arxiv_2210_00518.printedMulLastCoeff`),
   and line 95 specifies truncating multiplication and division after the $n$-th element (retaining
   degrees $0, \dots, n$). In `TruncatedPolynomial R n`, the $n$-th coefficient of $A \times B$ is
   therefore the Cauchy convolution $\sum_{j=0}^n A_j \times B_{n-j}$
   (`Papers.arxiv_2210_00518.repairedProductFormula`,
   `Papers.arxiv_2210_00518.repairedProductFormula_last`). Taking the untruncated final entry
   $A_n \times B_n$ as the truncated $n$-th component agrees only at $n = 0$
   (`Papers.arxiv_2210_00518.printedMulLastCoeff_eq_of_zero`) and fails for every $n \ge 1$
   (`Papers.arxiv_2210_00518.uncorrectedProductFormula_counterexample` and
   `Papers.arxiv_2210_00518.uncorrectedProductFormula_tensor_counterexample`, exhibiting $A = 1$
   and $B = \varepsilon^n$ with true $n$-th coefficient `1 ≠ 0`).
5. **Concrete modeling choices (`arXiv:2210.00518v2`)**:
   - **Neural-network activation and derivative loss**: `evalVecPINN`, `evalScalarPINN`, and
     `evalSurrogateIC` instantiate the DeepXDE MLP models (`pde_diff.tex:189, 367-374`) with
     `Real.tanh`, and `derivLoss` (`pde_diff.tex:47`) specializes the grid norm `‖·‖_{Γ_x}` to
     mean squared error (`NeuralNetwork.dataLoss`) matching `NeuralNetwork.pinnLoss`.
   - **Ambient Levi-Civita carrier**: Finite Levi-Civita expressions (Eq. (4), `pde_diff.tex:71-75`)
     are modeled inside `HahnSeries ℝ ℝ` so real-exponent finite sums and intermediate quotients
     (such as `rationalCancelExample` on line 99) evaluate in a single ordered non-Archimedean field.
   - **Second-order PDE reduction (`pde_diff.tex:115`)**: For a second-order-in-time PDE
     $U_{tt} = G(U, U_t, U_x, U_{tx}, U_{xx}, t, x)$, the auxiliary system `(U, V)` with $U_t = V$
     has $V_t$ independent of $V_{xx} = U_{txx}$ (`IsSecondOrderPDESolutionOn`,
     `secondOrderPDESystemEquiv`), matching the wave-equation system `V_t = C² U_{xx}` in Eq. (31).
6. **Additional analytical and typographical notes (`arXiv:2210.00518v2`)**:
   - **Allen–Cahn initial slope at $x = \pm 1$ (`pde_diff.tex:426-434`)**:
     The initial condition $g(x) = x^2 \cos(\pi x)$ satisfies periodic boundary values
     $g(-1) = g(1) = -1$ (`Papers.arxiv_2210_00518.allenCahnIC_endpoint_value_eq`), whereas its
     spatial derivative has jump $g'(-1) = 2 \ne -2 = g'(1)$
     (`Papers.arxiv_2210_00518.allenCahnIC_endpoint_deriv_ne`); periodicity of $(U, U_x)$ is
     imposed softly via the PINN boundary loss rather than $C^1$-periodicity at $t = 0$.
   - **Minor source cross-reference and table typos**: Lines 298 and 330 cite Eq. (15) (Heat) in
     place of Eq. (20) (Diffusion) and Eq. (25) (Wave), line 154 writes $f_{1,1}$ for $F_{1,1}$,
     and Table 1 (line 243) prints `6.57e-148` (for `6.57e-14`); these do not affect the formal
     definitions.
