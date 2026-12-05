# Relativistic Non-Abelian Chern–Simons–Higgs Vortex Equations on Graphs

## Formalization Notes

1. **Single-vertex boundary case $\lambda = \lambda_0$ in Theorem 1.1(i) (Section 1, Eq. (1.8), and Section 3, Lemma 3.1 / Eq. (3.7))**:
   - **Source statement**: Theorem 1.1(i) states that if Eq. (1.1) admits a solution on a finite connected graph $G = (V, E)$, then $\lambda > \lambda_0$.
   - **Note**: In Section 3 (Eq. (3.14)–(3.15)), strict inequality relies on $\int_V (\mathbf{U} - \frac{\mathbf{1}}{2})^T Q (\mathbf{U} - \frac{\mathbf{1}}{2}) \, d\mu > 0$ (or equivalently $U_i \not\equiv 1/2$ for some $i$). Whenever the vortex source density is non-constant on $V$ (which forces $|V| \ge 2$) or $N = 0$ with $\lambda > 0$, $U_i \equiv 1/2$ for all $i$ cannot solve Eq. (1.1), so $\lambda > \lambda_0$ holds strictly. However, when $|V| = 1$ (a single vertex with no edges, $\Delta u \equiv 0$) and $N_1 = 1$, the constant state $U_1 \equiv 1/2$ solves Eq. (1.1) at exact equality $\lambda = \lambda_0$.
   - **Lean witness & sharp statement**: `saturated_single_vertex_counterexample` (`Papers/arxiv_2203_08747/VortexConstraints.lean`) constructs a genuine connected single-vertex graph `⊥ : SimpleGraph (Fin 1)` (`μ 0 = 1`, Cartan matrix $A_1 = (2)$, $R_0 = 1/2$, $N_0 = 1$) where $u_0(0) = -\ln 4$ ($U_0 \equiv 1/2$) solves Eq. (1.1) at $\lambda = \lambda_0 = 16\pi$. The sharp general bound $\lambda \ge \lambda_0$ is proved in `necessary_lambda_ge_criticalLambda0`, and the strict bound $\lambda > \lambda_0$ under non-constant vortex source density or $N = 0$ is proved in `necessary_lambda_gt_criticalLambda0` (`Papers/arxiv_2203_08747/VortexConstraints.lean`) and `nonAbelianCSH_main_theorem` (`Papers/arxiv_2203_08747/MainTheorem.lean`).

2. **Domain symbol typo in Lemma 2.4 (Section 2, Eq. (2.4))**:
   - **Source statement**: Lemma 2.4 writes $\|u\|_{L^r(V)} \le \|u\|_{L^s(U)}^\theta \|u\|_{L^t(U)}^{1-\theta}$ with $U$ in place of $V$ on the right-hand side.
   - **Resolution**: Formalized with $V$ on both sides in `muLpNorm_le_rpow_mul_rpow` (`Papers/arxiv_2203_08747/GraphSobolev.lean`).

3. **Equation cross-reference in Proposition 2.6 (Section 2)**:
   - **Source statement**: Proposition 2.6 refers to a solution of Eq. (1.1) (the non-Abelian system) rather than Eq. (2.6) (the scalar Abelian Chern–Simons–Higgs equation of Theorem 2.5).
   - **Resolution**: Formalized for subsolutions `IsAbelianCSHSubsolution` and solutions `IsAbelianCSHSolution` of Eq. (2.6) in `le_abelianMaximalSol` (`Papers/arxiv_2203_08747/AbelianThreshold.lean`).

4. **Exponent typo in Eq. (4.45) (Section 4, proof of Lemma 4.5)**:
   - **Source statement**: Display Eq. (4.45) writes $\int_V e^{\frac{w}{4\epsilon \|\nabla w\|_2^2}} \, d\mu$ with $w$ in place of $w^2$ before applying the Trudinger–Moser inequality (Lemma 2.3).
   - **Resolution**: Formalized with the squared exponent $w^2 / (4\varepsilon \|\nabla w\|_2^2)$ in `exists_muIntegral_exp_le_mul_exp_grad` (`Papers/arxiv_2203_08747/GraphSobolev.lean`).

5. **Small-$\lambda$ sign of $\ln \lambda$ in Lemma 4.5 (Eq. (4.41)) and Lemma 4.6 (Eq. (4.50)), and boundary nonemptiness guard**:
   - **Source statement**: Lemma 4.5 states the coercivity lower bound with $-C(\ln \lambda + 1)$ and Lemma 4.6 states the boundary lower bound with $-C(1 + \ln \lambda + \sqrt{\lambda})$, without explicitly restricting to $\lambda \ge 1$. For $0 < \lambda < 1$, $\ln \lambda < 0$, so replacing $\ln \lambda$ with $|\ln \lambda|$ is needed for the lower bounds to hold uniformly for all $\lambda > 0$. In addition, in Lean's `Real.sInf`, taking `sInf` of an empty boundary set $\partial \mathscr{A}$ evaluates to $0$.
   - **Resolution**: In `coercivity_energyAlongRoot` and `coercivity_constrainedEnergyJ` (`Papers/arxiv_2203_08747/VariationalExistence.lean`), and in `boundary_lower_bound_constrainedEnergyJ` and `sInf_boundary_constrainedEnergyJ_ge` (`Papers/arxiv_2203_08747/BoundaryComparison.lean`), $\ln \lambda$ is replaced by $|\ln \lambda|$ so the estimates hold for all $\lambda > 0$ (matching the paper's expressions for $\lambda \ge 1$). In `sInf_boundary_constrainedEnergyJ_ge`, an explicit `(admissibleSetA ... \ admissibleInteriorA ...).Nonempty` hypothesis guards against an empty boundary.

## Source & Attribution

- **Title**: *Existence of solutions to relativistic non-Abelian Chern-Simons-Higgs vortex equations on graphs*
- **Author(s)**: Yuanyang Hu
- **Copyright**: Copyright © 2022 Yuanyang Hu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.08747 (`arXiv:2203.08747v1`); arXiv math.AP (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all compiled mathematical sections (Sections 1–4) and the main existence theorem (Theorem 1.1) of Yuanyang Hu, *Existence of solutions to relativistic non-Abelian Chern-Simons-Higgs vortex equations on graphs* (`arXiv:2203.08747v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Graph calculus and discrete functional inequalities (Section 2)**: Weighted graph Laplacian $\Delta$, carré du champ $\Gamma(u,v)$, zero-mean subspace $H^0(V)$ and Poisson solver, discrete $W^{1,2}(V)$ compactness (Lemma 2.1), Poincaré inequality (Lemma 2.2), Trudinger–Moser inequality (Lemma 2.3), $L^r$ interpolation (Lemma 2.4), and the Abelian Chern–Simons–Higgs threshold, extremal solution, monotonicity, and $\lambda \to \infty$ asymptotics (Theorem 2.5 and Propositions 2.6–2.8).
- **Cartan matrix decomposition and quadratic forms (Sections 1 & 3)**: Symmetrization $K^T = PS$, positivity of $R = (K^T)^{-1}\mathbf{1}$ and $Q^{-1}$, positive definiteness of $A = P^{-1}S^{-1}P^{-1}$ and $Q = R S R$, spectral coercivity $\gamma \sum_i x_i^2 \le x^T A x$, and concrete witnesses for rank-1 $A_1$ and non-symmetric rank-2 $B_2$.
- **Reduction, necessary threshold, and constrained variational method (Sections 3–4)**: Background subtraction $u_i = \ln R_i + u_i^0 + v_i$, necessary threshold $\lambda \ge \lambda_0$ (Eq. (1.8), Lemma 3.1) with strict inequality $\lambda > \lambda_0$ whenever the vortex source density is non-constant on $V$ or $N = 0$ (Theorem 1.1(i); see `## Formalization Notes` for the single-vertex boundary witness at $\lambda = \lambda_0$), Brouwer-degree solvability of the algebraic constraints (Lemmas 4.1–4.3), exponential moment interpolation and coercivity of $J(\mathbf{w})$ (Lemmas 4.4–4.5), boundary vs. interior comparison estimates (Lemmas 4.6–4.7), uniqueness and continuity of $\mathbf{t}(\mathbf{w})$ and $\mathbf{c}(\mathbf{w})$ on $\mathscr{A}$, compactness extraction of an interior minimizer $\mathbf{w}_0 \in \mathscr{A}^\circ$, Implicit Function Theorem differentiability of $\mathbf{c}(\mathbf{w})$ on $\mathscr{A}^\circ$, Euler–Lagrange stationarity via Eq. (3.11), and supercritical existence for $\lambda > \lambda_1 > \lambda_0$ (Theorem 1.1(ii)).

## Module Map

| Paper Section | Lean Module | Key Declarations |
|---|---|---|
| Section 2 (Preliminaries) | `Papers/arxiv_2203_08747/GraphCalculus.lean` | `IsPosVertexMeasure`, `muLaplacian`, `carreDuChamp`, `zeroMeanSubspace`, `poissonZeroMean` |
| Section 2 (Lemmas 2.1–2.4) | `Papers/arxiv_2203_08747/GraphSobolev.lean` | `muLpNorm`, `graphW12Norm`, `exists_subseq_tendsto_graphW12Norm_of_bdd`, `exists_poincare_const_zeroMean`, `exists_trudinger_moser_const`, `muLpNorm_le_rpow_mul_rpow` |
| Sections 1 & 3 (Matrix $K = S^T P$) | `Papers/arxiv_2203_08747/CartanMatrix.lean` | `IsCartanDecomposition`, `rowSumInvKT`, `matrixA`, `matrixQ`, `sourceVecB`, `minEigenvalueA`, `isCartanDecomposition_cartanB2` |
| Section 2 (Thm 2.5, Props 2.6–2.8) | `Papers/arxiv_2203_08747/AbelianThreshold.lean` | `IsAbelianCSHSolution`, `critLambdaAbelian`, `exists_abelianCSHSolution_of_gt_critLambdaAbelian`, `abelianMaximalSol`, `le_abelianMaximalSol`, `abelianMaximalSol_mono`, `tendsto_abelianMaximalSol_zero` |
| Section 3 & Section 4 ($I(\mathbf{v})$) | `Papers/arxiv_2203_08747/VortexConstraints.lean` | `IsNonAbelianCSHSolution`, `IsReducedCSHSolution`, `criticalLambda0`, `necessary_lambda_ge_criticalLambda0`, `necessary_lambda_gt_criticalLambda0`, `saturated_single_vertex_counterexample`, `vortexEnergyI` |
| Section 4 (Lemmas 4.1–4.3) | `Papers/arxiv_2203_08747/ConstraintSolver.lean` | `admissibleSetA`, `admissibleInteriorA`, `constraintMapF`, `constraint_apriori_bounds`, `exists_constraintRoot`, `constraintRootT`, `constraintConstC`, `integral_constraint_of_constraintConstC` |
| Section 4 (Lemmas 4.4–4.5) | `Papers/arxiv_2203_08747/VariationalExistence.lean` | `energyAlongRoot`, `constrainedEnergyJ`, `energyAlongRoot_eq_reduced`, `exp_integral_bound_of_mem_admissibleSetA`, `coercivity_constrainedEnergyJ` |
| Section 4 (Lemmas 4.6–4.7) | `Papers/arxiv_2203_08747/BoundaryComparison.lean` | `boundary_momentA1_mul_rootT_le`, `boundary_lower_bound_constrainedEnergyJ`, `interiorRefW`, `exists_interior_strict_below_boundary` |
| Section 4 (Compactness on $\mathscr{A}$) | `Papers/arxiv_2203_08747/MinimizerExistence.lean` | `constraintRoot_unique`, `continuousOn_constraintRootT`, `continuousOn_constrainedEnergyJ`, `exists_isMinOn_admissibleInteriorA` |
| Sections 1 & 4 (Theorem 1.1) | `Papers/arxiv_2203_08747/MainTheorem.lean` | `hasDerivAt_constraintConstC_line`, `isReducedCSHSolution_of_isMinOn_admissibleInteriorA`, `exists_nonAbelianCSHSolution_of_gt_critLambda`, `nonAbelianCSH_main_theorem` |
| Umbrella Re-export | `Papers/arxiv_2203_08747.lean` | Re-exports all modules above |
