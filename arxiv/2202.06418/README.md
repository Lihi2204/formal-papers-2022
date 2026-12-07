# On a Boundary Updating Method for the Scalar Stefan Problem (`arXiv:2202.06418v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Evangelos F. Magirou, Paraskevas Vassalos, and Nikolaos Barakitis, *On a Boundary Updating Method for the Scalar Stefan Problem* (`arXiv:2202.06418v1`).

## Formalization Notes

The notes below record minor sign, notation, and typographical discrepancies observed in `StefanVer3a.tex` (`arXiv:2202.06418v1`) during formalization, together with the corresponding sharp formulations and compiling counterexamples in `Papers/arxiv_2202_06418/ErrataWitnesses.lean`.

### 1. Neumann Sign Convention at $x = 0$ (Section 2, Equation (7) vs. Equation (10); Section 3.1, Line 277; Section 4.1, Equation (28) vs. Line 335)

- **Source location**: `StefanVer3a.tex`, Equation (7) (line 124), Equation (10) (line 143), Section 3 Lemma 3.1 (line 157), Section 3.1 (line 277), Section 4.1 Equation (28) (line 308) vs. line 335, and Section 4.2 (line 407).
- **Note**: Equation (7) writes $\frac{\partial U}{\partial x}(0, t) = h(t) \ge 0$ with $h > 0$, whereas physical heating into the liquid region $x > 0$, the modified Neumann transform (10) ($\mathcal{R}(s)(t) = \int_0^t h(z)\, dz - \int_0^{s(t)} U^s(x, t)\, dx$), the proof of Lemma 3.1 ($-U_x(0, t) = h(t)$), and benchmark `(ii)` in Section 4.2 ($T_x(0, t) = -e^t$) use the inward heat-flux convention $-U_x(0, t) = h(t) \ge 0$. Similarly, the Section 3.1 pseudocode (line 277) writes `s1(i) = -trapz(h_vec(1:i))dt - trapz(F(:,i))s(i)dx`, matching literal $U_x(0, t) = h(t)$ rather than $-U_x(0, t) = h(t) \ge 0$. In Section 4.1, Equation (28) (line 308) writes $\frac{\partial F}{\partial \xi}\big|_{\xi=0} = s(t)h(t)$, whereas the ghost-point substitution $F_{-1}^n = F_1^n - 2 h^n s^n \Delta\xi$ on line 335 corresponds to the inward-flux convention $\frac{\partial F}{\partial \xi}(0, t) = -s(t)h(t)$.
- **Counterexample & Formalization**: On $s(t) = t$, $T = 1$, and $h(t) = e^t > 0$, imposing the literal sign $U_x(0, t) = e^t > 0$ with $U(s(t), t) = 0$ yields $U(x, t) = 1 - e^{t - x}$, which satisfies $U(0, 1) = 1 - e < 0$, giving a counterexample to nonnegativity of $U$ (`literal_neumann_negative_temp_counterexample` in `ErrataWitnesses.lean`). `Defs.lean`, `IterativeAlgorithm.lean`, and `BoundaryImmobilization.lean` formalize both conventions explicitly (`IsFixedBoundaryNeumannSol`, `bimInwardTrapzUpdate`, and `hasDerivWithinAt_immobilizeTemp_neumann_left` for inward flux $-U_x(0, t) = h(t)$, and `IsFixedBoundaryLiteralNeumannSol`, `bimTrapzUpdate`, and `hasDerivWithinAt_immobilizeTemp_literalNeumann_left` for literal $U_x(0, t) = h(t)$) and relate them via sign negation.

### 2. Typographical Minus Sign in the Reversal Lemma Conclusion (Section 3, Lemma 3.1, Line 162)

- **Source location**: `StefanVer3a.tex`, Lemma 3.1, line 162 (and perturbation sign on line 157).
- **Note**: Line 162 concludes $\mathcal{R}(s_1) \ge -\mathcal{R}(s_2)$ instead of $\mathcal{R}(s_1) \ge \mathcal{R}(s_2)$, although the preceding identity (11) (lines 158–161) computes $\mathcal{R}(s_1)(t) - \mathcal{R}(s_2)(t) \ge 0$.
- **Counterexample & Formalization**: On $(s_1, U_1) = (\mathrm{neumannPerturbedS}_1, \mathrm{neumannPerturbedU}_1)$ and $(s_2, U_2) = (\mathrm{exactStefanS}, \mathrm{exactStefanU})$ with $h(t) = e^t$ and $T = 1$, one has $\mathcal{R}(s_2)(1) = 1 > 0$ and $\mathcal{R}(s_1)(1) \ge 1 > -1 = -\mathcal{R}(s_2)(1)$ (`reversal_neg_rhs_counterexample` in `ErrataWitnesses.lean`). `neumann_reversal` in `IterativeAlgorithm.lean` proves $\mathcal{R}(s_2)(t) \le \mathcal{R}(s_1)(t)$ directly via the parabolic Neumann comparison principle without requiring an $\epsilon$-continuity assumption.

### 3. Reversed Inequality and Sign in the Upper-Domination Sandwich Chain (Section 3, Proposition 3.2, Line 184)

- **Source location**: `StefanVer3a.tex`, Proposition 3.2, Equation (14) (line 184).
- **Note**: For $s \ge s^*$, Equation (14) writes
  $$s - s^* \ge \frac{s - s^*}{2} \le s^* - \mathcal{P}^{1/2}(s) \ge \frac{\mathcal{R}(s) - s^*}{2} \ge \mathcal{R}(s) - s^*,$$
  mixing $\le$ with $\ge$ and writing $s^* - \mathcal{P}^{1/2}(s)$ instead of $\mathcal{P}^{1/2}(s) - s^*$.
- **Counterexample & Formalization**: For $s^*(1) = 1$, $s(1) = 2$, and $\mathcal{R}(s)(1) = 0$, one has $\mathcal{P}^{1/2}(s)(1) = 1$, so $(s(1) - s^*(1))/2 = 1/2 > 0 = s^*(1) - \mathcal{P}^{1/2}(s)(1)$ (`upper_sandwich_sign_counterexample` in `ErrataWitnesses.lean`). `halfAveraged_sandwich_of_ge` in `IterativeAlgorithm.lean` proves the monotone chain
  $$\mathcal{R}(s)(t) - s^*(t) \le \frac{\mathcal{R}(s)(t) - s^*(t)}{2} \le \mathcal{P}^{1/2}(s)(t) - s^*(t) \le \frac{s(t) - s^*(t)}{2} \le s(t) - s^*(t).$$

### 4. Uniform Norm Definition (Section 3, Proposition 3.3, Line 198)

- **Source location**: `StefanVer3a.tex`, Section 3, line 198.
- **Note**: Line 198 writes $\|s_1 - s_2\| \equiv \min_t |s_1(t) - s_2(t)|$ for $t \le T$, whereas the proof of Proposition 3.3 (lines 214–218) evaluates $\|s_1 - s_2\| \equiv \max_t |s_1(t) - s_2(t)|$.
- **Counterexample & Formalization**: For distinct admissible Stefan boundaries $s_1(t) = t$ and $s_2(t) = 2t$ on $[0, 1]$, $\inf_{t \in [0, 1]} |s_1(t) - s_2(t)| = |s_1(0) - s_2(0)| = 0$, whereas $\sup_{t \in [0, 1]} |s_1(t) - s_2(t)| = 1$ (`min_norm_degeneracy_counterexample` in `ErrataWitnesses.lean`). `intervalSupNorm` in `IterativeAlgorithm.lean` defines $\|f\| = \sup_{t \in [0, T]} |f(t)|$.

### 5. Missing Factor $s(t)$ in the Transformed Stefan Condition (Section 4.1, Equation (26), Line 303)

- **Source location**: `StefanVer3a.tex`, Section 4.1, Equation (26) (line 303).
- **Note**: Under $\xi = x / s(t)$ and $F(\xi, t) = U(x, t)$, the chain rule gives $\frac{\partial F}{\partial \xi}(1, t) = s(t) \frac{\partial U}{\partial x}(s(t), t)$, so the Stefan condition $\beta(s(t)) \frac{ds}{dt} = -\frac{\partial U}{\partial x}(s(t), t)$ transforms to $s(t) \beta(s(t)) \frac{ds}{dt} = -\frac{\partial F}{\partial \xi}\big|_{\xi=1}$. Equation (26) omits the factor $s(t)$ and writes $\beta \frac{ds}{dt} = -\frac{\partial F}{\partial \xi}\big|_{\xi=1}$.
- **Counterexample & Formalization**: On the exact benchmark $U(x, t) = e^{t - x} - 1$, $s(t) = t$, $\beta \equiv 1$, we have $F(\xi, t) = e^{t(1 - \xi)} - 1$, so $-\frac{\partial F}{\partial \xi}(1, 1/2) = 1/2 = s(1/2)$, whereas $\beta \frac{ds}{dt}(1/2) = 1 \ne 1/2$ (`immobilized_stefan_missing_s_counterexample` in `ErrataWitnesses.lean`). `hasDerivWithinAt_immobilizeTemp_stefan_right` in `BoundaryImmobilization.lean` proves the exact transformed Stefan condition with the factor $s(t)$.

### 6. Swapped $L^n$ and $R^n$ Matrices in Section 4.1.1 Pseudocode (Line 398 vs. Equation (36))

- **Source location**: `StefanVer3a.tex`, Section 4.1.1, line 398 (versus Equation (36), line 383), and line 326.
- **Note**: Equation (36) (line 383) derives $L^n f^n = R^n F^{n-1} + E^n \implies f^n = (L^n)^{-1}(R^n F^{n-1} + E^n)$, whereas line 398 writes $F(:, n) = (R^n)^{-1}(L^n F(:, n-1) + E^n)$, swapping $L^n$ and $R^n$. (Additionally, line 326 prints $z^n = z(d\Delta t)$ for $z(n\Delta t)$.)
- **Counterexample & Formalization**: For $N = 1$, $\rho^n = 2$, and $\sigma^n \equiv 0$, $L^n = \mathrm{bimLeftMatrix}\ 1\ 2\ 0$ is strictly row diagonally dominant and invertible ($\det L^n = 16 \ne 0$), whereas $R^n = \mathrm{bimRightMatrix}\ 1\ 2\ 0$ has $\det R^n = 0$ and is non-invertible (`bim_rhs_matrix_singular_counterexample` in `ErrataWitnesses.lean`). `BoundaryImmobilization.lean` formalizes the linear system $L^n f^n = R^n f^{n-1} + E^n$ (`bimMatrixSystem_iff_nodal`) and proves invertibility of $L^n$ (`bimLeftMatrix_isUnit`).

### 7. Transversality Sign and Linearized ODE Order in Section 5 (Equations (41), (42), and (45))

- **Source location**: `StefanVer3a.tex`, Equations (41) (line 497), (42) (line 501), and (45) (line 517).
- **Note**:
  1. In Equations (41) and (42), vanishing of the free-endpoint variation at $t = T$ requires $U^s_x(y(T), T) + y'(T) = 0$, i.e., $y'(T) = -U^s_x(y(T), T)$, whereas lines 497 and 501 write $y'(T) = U^s_x(y(T), T)$ without the minus sign.
  2. For the linearized quadratic objective (44), Equation (45) (line 517) writes a second-order ODE $\xi'' + \beta(t)\xi + \alpha(t) = 0$, whereas the multiplicative discrepancy-reduction derivation on lines 521–522 uses the first-order zero-residual ODE $\dot{\xi}(t) + \beta(t)\xi(t) + \alpha(t) = 0$.
- **Counterexample & Formalization**: On the exact benchmark solution $(s^*, U^*)$ at $T = 1$, $(s^*)'(1) = 1 = -U^*_x(s^*(1), 1) \ne U^*_x(s^*(1), 1) = -1$ (`euler_lagrange_transversality_sign_counterexample` in `ErrataWitnesses.lean`). `VariationalImprovement.lean` formalizes the exact boundary term $2(U_x(y(T), T) + y'(T))\eta(T)$ (`eulerLagrange1_ibp_identity`, `eulerLagrange2_ibp_identity`) and proves strict multiplicative discrepancy reduction under the first-order linearized residual equation $\dot{\xi}(t) + \beta(t)\xi(t) + \alpha(t) = 0$ (`exists_mul_decrease_stefanDiscrepancy2`, `exists_strict_decrease_stefanDiscrepancy2`).

## Source & Attribution

- **Title**: *On a Boundary Updating Method for the Scalar Stefan Problem*
- **Author(s)**: Evangelos F. Magirou, Paraskevas Vassalos, Nikolaos Barakitis
- **Copyright**: Copyright © 2022 Evangelos F. Magirou, Paraskevas Vassalos, Nikolaos Barakitis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.06418 (`arXiv:2202.06418v1`); arXiv math.NA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers the mathematical definitions, lemmas, propositions, transformations, discretizations, and variational discrepancy arguments in Sections 2–5 of `StefanVer3a.tex` (`arXiv:2202.06418v1`), verified under standard Lean axioms:

- **Section 2 — Free-Boundary Stefan Problem & Boundary-Updating Operator $\mathcal{R}$** (`Papers.arxiv_2202_06418.Defs`):
  - Admissible moving interfaces `IsStefanBoundary`, classical fixed-boundary heat solutions `IsFixedBoundaryHeatSol`, divergence-flux regularity `HasHeatDivergenceFlux`, Fixed Boundary Dirichlet and Neumann problems (`IsFixedBoundaryDirichletSol`, `IsFixedBoundaryNeumannSol`, `IsFixedBoundaryLiteralNeumannSol`), and free-boundary Stefan problems (`IsStefanDirichletSol`, `IsStefanNeumannSol`).
  - Parabolic uniqueness and spatial-derivative uniqueness on moving-boundary slabs (`IsFixedBoundaryDirichletSol.eqOn`, `IsFixedBoundaryNeumannSol.eqOn`), proved via the weak maximum and comparison principles in `PaperLib.Analysis.PDE.MovingBoundaryHeat.MaximumPrinciple`.
  - The integrated boundary-updating operator $\mathcal{R}$ (`stefanUpdateOf`, `dirichletUpdateOp`, `neumannUpdateOp`), its divergence-theorem reformulations (`stefanUpdateOf_eq_modRTransform`, `stefanUpdateOf_eq_modRTransformNeumann`) via `PaperLib.Analysis.PDE.MovingBoundaryHeat.FluxIdentity`, fixed-point equivalence with the unit-latent-heat Stefan problem (`isStefanNeumannSol_one_of_fixedPoint`, `fixedPoint_of_isStefanNeumannSol_one`, `isStefanDirichletSol_one_of_fixedPoint`, `fixedPoint_of_isStefanDirichletSol_one`), and the exact exponential benchmark `(exactStefanS, exactStefanU)`.
- **Section 3 — Modified Iterative Algorithm $\mathcal{P}^\alpha$** (`Papers.arxiv_2202_06418.IterativeAlgorithm`):
  - Nonnegativity, domain-monotonicity comparison, and order reversal of $\mathcal{R}$ for Fixed Boundary Neumann problems (`nonneg_of_isFixedBoundaryNeumannSol`, `le_of_isFixedBoundaryNeumannSol_le`, `neumann_reversal`).
  - Convex-combination operators $\mathcal{P}^\alpha(s) = \alpha \mathcal{R}(s) + (1 - \alpha) s$ (`modifiedOp`), fixed-point equivalence (`modifiedOp_fixedPoint_iff`), and half-averaged sandwich inequalities around a Stefan equilibrium (`halfAveraged_sandwich_of_le`, `halfAveraged_sandwich_of_ge`).
  - Uniform supremum norm (`intervalSupNorm`), contraction bounds under order reversal (`modifiedOp_contraction_of_reversal`), min-max optimal weight $\alpha = 1 / (\gamma + 1)$ (`minmax_max_mul_sub_eq`, `modifiedOp_optimal_contraction_of_reversal`), and instantiated PDE contraction theorems (`neumannModifiedOp_contraction`, `dirichletModifiedOp_contraction`).
  - Left-wall flux sign and domain monotonicity for Fixed Boundary Dirichlet problems (`dirichlet_deriv_zero_nonpos`, `dirichlet_deriv_zero_mono`) and Dirichlet order reversal (`dirichlet_reversal`).
  - Composite trapezoidal Boundary Immobilization update rule (`trapzIntegral`, `bimTrapzUpdate`, `bimInwardTrapzUpdate`, `bimInwardTrapzUpdate_antitone`) and curved-interface analytical PDE witnesses (`neumann_reversal_and_sandwich_witness`, `dirichlet_reversal_and_deriv_witness`).
- **Section 4 — Boundary Immobilization Technique & Crank–Nicolson System** (`Papers.arxiv_2202_06418.BoundaryImmobilization`):
  - Boundary Immobilization coordinate transformation $\xi = x / s(t)$, $F(\xi, t) = U(\xi s(t), t)$ (`immobilizeTemp`, `recoverTemp`), chain-rule spatial and temporal derivatives, transformed advection–diffusion PDE (`immobilized_heat_pde`), transformed Dirichlet, Neumann, and Stefan boundary conditions, spatial integral scaling (`integral_eq_mul_integral_immobilizeTemp`), and squared-boundary identity $s s' = z'/2$ (`hasDerivAt_sq_half_eq_mul_deriv`).
  - Crank–Nicolson difference equations and tridiagonal matrix system $L^n f^n = R^n f^{n-1} + E^n$ (`bimLeftMatrix`, `bimRightMatrix`, `bimRhsVector`, `bimMatrixSystem_iff_nodal`), plus strict row diagonal dominance and invertibility of $L^n$ (`bimLeftMatrix_isStrictlyRowDiagDominant`, `bimLeftMatrix_isUnit`, `bimLeftMatrix_mulVec_bijective`) via `PaperLib.LinearAlgebra.Matrix.DiagDominant`.
  - Discrete $L^2$ error (`discreteL2Error`), dyadic refinement step (`dyadicGridStep`), empirical convergence order (`empiricalConvergenceOrder`), and exact benchmark witness (`immobilize_exactStefan_witness`). Empirical simulation runs and numerical tables in Section 4.2 are outside the scope of deductive formalization.
- **Section 5 — Variational Discrepancy Reduction** (`Papers.arxiv_2202_06418.VariationalImprovement`):
  - Quadratic Stefan discrepancy functionals $D_1$ and $D_2$ (`stefanDiscrepancy1`, `stefanDiscrepancy2`), coincidence $D_2(s) = D_1(s)$ along zero-interface profiles (`stefanDiscrepancy2_eq_stefanDiscrepancy1_of_vanish`), global optimality by inspection of the first-order interface ODE (`isMinOn_stefanDiscrepancy1_of_ode`), first-variation Euler–Lagrange integration-by-parts identities (`eulerLagrange1_ibp_identity`, `eulerLagrange2_ibp_identity`), linearized residual minimization (`linearizedDiscrepancy_eq_zero_of_ode`), and strict multiplicative discrepancy reduction $D_2(s + \varepsilon\xi) < D_2(s)$ for small $\varepsilon > 0$ (`exists_mul_decrease_stefanDiscrepancy2`, `exists_strict_decrease_stefanDiscrepancy2`).

## Module Map

- `Papers/arxiv_2202_06418.lean`: Top-level module re-exporting all formalization submodules.
- `Papers/arxiv_2202_06418/Defs.lean`: Section 2 problem formulations, uniqueness, operator $\mathcal{R}$, divergence transforms, fixed-point equivalence, and exact benchmark solution.
- `Papers/arxiv_2202_06418/IterativeAlgorithm.lean`: Section 3 reversal lemmas, modified operators $\mathcal{P}^\alpha$, sandwich and contraction bounds, trapezoidal updates, and curved-interface PDE witnesses.
- `Papers/arxiv_2202_06418/BoundaryImmobilization.lean`: Section 4 Boundary Immobilization PDE transform, Crank–Nicolson tridiagonal linear system, diagonal-dominance invertibility, and discrete $L^2$ error definitions.
- `Papers/arxiv_2202_06418/VariationalImprovement.lean`: Section 5 variational discrepancy functionals, Euler–Lagrange identities, linearized improvement ODE, and strict multiplicative discrepancy reduction.
- `Papers/arxiv_2202_06418/ErrataWitnesses.lean`: Machine-checked counterexamples for the statement discrepancies listed in `## Formalization Notes`.
- Supporting `PaperLib` modules: `PaperLib.Analysis.PDE.MovingBoundaryHeat.Defs`, `PaperLib.Analysis.PDE.MovingBoundaryHeat.MaximumPrinciple`, `PaperLib.Analysis.PDE.MovingBoundaryHeat.FluxIdentity`, and `PaperLib.LinearAlgebra.Matrix.DiagDominant`.
