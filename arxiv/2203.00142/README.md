# Mean field Kuramoto models on graphs (`arXiv:2203.00142v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Wuchen Li and Hansol Park, *Mean field Kuramoto models on graphs* (`arXiv:2203.00142v1`, submitted 2022-02-28; compiled source `perturbation_220301_.tex`).

## Scope & Verification

All mathematical definitions, lemmas, propositions, theorems, remarks, and analytical examples in Sections 2–5 and Appendix A of `arXiv:2203.00142v1` are formalized inside `namespace Papers.arxiv_2203_00142` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, verified entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems and zero `sorry`s.

- **Non-theorem simulation boundary**: Section 5 (§5.1, §5.2, §5.3, Figures 1–3 and 7–8) includes time-stepped numerical ODE simulation plots (`Δt = 0.01`). The underlying analytical rate inequalities (§5.1), graph topologies, equilibrium verifications, reflection symmetries, and initial-velocity properties (§5.2, Examples 5.1–5.3) are formalized as theorems; the discrete numerical trajectory plots themselves are empirical illustrations rather than mathematical theorems.
- **Source discrepancies**: Six mathematical discrepancies in the compiled preprint (`arXiv:2203.00142v1`) were identified during formalization. Each is documented with a compiling Lean counterexample and a proved sharp repair in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Paper Coverage | Main Declarations |
| --- | --- | --- |
| [`Defs.lean`](Papers/arxiv_2203_00142/Defs.lean) | §3.1–§3.2 definitions | `IsRegularSimplexOnSphere`, `kuramotoGraphPotential`, `IsEdgeWeight`, `IsMinIncreasingWeight`, `minPowWeight`, `isMinIncreasingWeight_minPowWeight`, `SolvesGraphFirstOrder`, `SolvesCompleteFirstOrder`, `SolvesDiscreteHamiltonian`, `SolvesCompleteSecondOrder`, `completeEquilibriumSet`, `graphEquilibriumSet` |
| [`FirstOrderComplete.lean`](Papers/arxiv_2203_00142/FirstOrderComplete.lean) | §3.2 Lemmas 3.1–3.3, Thm 3.1, Rem 3.1 | `exists_tendsto_completeEquilibriumSet`, `equal_of_equal_initial_completeFirstOrder`, `lt_of_lt_initial_completeFirstOrder`, `completeFirstOrder_gap_ge_initial`, `completeFirstOrder_maxSet_gap_ge_initial`, `tendsto_completeFirstOrder_maxSet`, `completeFirstOrder_stable_dirac`, `completeFirstOrder_unstable_equilibriumSetCard`, `volume_completeFirstOrder_tieSet_eq_zero` |
| [`FirstOrderRates.lean`](Papers/arxiv_2203_00142/FirstOrderRates.lean) | §3.2 Lemma 3.4, Eqs. (3.7)–(3.11), §5.1 | `kuramoto_rate_explicit`, `kuramoto_rate_finite_time_hitting`, `completeFirstOrder_minPow_deriv_bounds`, `completeFirstOrder_minPow_rates`, `completeFirstOrder_section5_1_rates`, `exists_solvesCompleteFirstOrder_minPowWeight`, `completeFirstOrder_section5_1_nonvacuity` |
| [`FirstOrderGraph.lean`](Papers/arxiv_2203_00142/FirstOrderGraph.lean) | §3.2 general graphs, Prop 3.1 | `tendsto_edge_dissipation_zero_graphFirstOrder`, `tendsto_min_abs_sub_min_zero_graphFirstOrder`, `limit_mem_graphEquilibriumSet`, `prop3_2_erratum_counterexample`, `prop3_2_repaired_reduction`, `prop3_2_repaired`, `exists_solvesGraphFirstOrder`, `exists_solvesCompleteFirstOrder`, `prop3_2_repaired_nonvacuity` |
| [`FirstOrderExamples.lean`](Papers/arxiv_2203_00142/FirstOrderExamples.lean) | §3.2 `C_4` bipolar example, §5.2 Ex 5.1–5.3 | `c4_bipolar_convergence`, `c4_bipolar_nonvacuity`, `ribbonGraph`, `pathGraph_six_eq_cycleGraph_deleteEdge`, `e4_1_equilibrium`, `e4_2_equilibrium`, `e4_3_equilibrium`, `e4_1_cycle6_symmetry_and_deriv0`, `e4_2_path6_deriv0`, `e4_3_ribbon_deriv0`, `section52_examples_nonvacuity` |
| [`TwoPointDynamics.lean`](Papers/arxiv_2203_00142/TwoPointDynamics.lean) | §3.3 Prop 3.2, Eqs. (3.16)–(3.18) | `twoPointHamiltonian`, `solvesCompleteSecondOrder_finTwo_to_twoPoint`, `literalF151_hamiltonian_deriv_and_invariant`, `twoPointSecondOrder_hamiltonian_const`, `twoPointSecondOrder_pos_strictMono_tendsto_one`, `twoPointSecondOrder_pow_two_exp_decay`, `twoPointSecondOrder_pow_gt_two_alg_decay`, `twoPointSecondOrder_pow_lt_two_finite_time` |
| [`TwoPointWitnesses.lean`](Papers/arxiv_2203_00142/TwoPointWitnesses.lean) | §3.3 Eq. (3.16) counterexamples & Prop 3.2 witnesses | `literalF151_not_conserves_hamiltonian`, `literalF151_alpha_two_finite_time_hitting`, `twoPointSecondOrder_pow_two_nonvacuity`, `twoPointSecondOrder_pow_gt_two_nonvacuity`, `twoPointSecondOrderOn_pow_lt_two_nonvacuity` |
| [`TwoPointAction.lean`](Papers/arxiv_2203_00142/TwoPointAction.lean) | §4 Prop 4.1 coordinate/action, Prop 4.2–4.3 | `SolvesTwoPointHamODEOn`, `xCoord`, `twoPointAction`, `xCoordAction`, `proposition_4_1_ode`, `proposition_4_1_action`, `xCoordAction_quad_unique_minimizer`, `twoPointActionTrue`, `proposition_4_2_action_erratum_counterexample`, `proposition_4_2_explicit_solution`, `twoPointDivergence`, `proposition_4_3_divergence` |
| [`TwoPointVariational.lean`](Papers/arxiv_2203_00142/TwoPointVariational.lean) | §4 Prop 4.1 Euler–Lagrange & `Fin 2` lift | `SolvesDiscreteHamiltonianOn`, `SolvesDiscreteHamiltonian.on`, `proposition_4_1_firstVariation`, `proposition_4_1_c1_euler_lagrange`, `proposition_4_1_critical_point_iff`, `proposition_4_1_local_min`, `solvesDiscreteHamiltonianOn_top_finTwo_to_twoPoint`, `proposition_4_1_lift_finTwo`, `proposition_4_1_nonvacuity` |
| [`TwoPointEntropy.lean`](Papers/arxiv_2203_00142/TwoPointEntropy.lean) | §4 Ex 4.1, Eqs. (4.7)–(4.8) | `example_4_1_shannon`, `example_4_1_renyi_formula`, `example_4_1_renyi_tendsto_one`, `example_4_1_renyi_tendsto_top`, `example_4_1_renyi_min_dirac`, `example_4_1_tsallis_tendsto_one`, `example_4_1_tsallis_min_dirac`, `{shannon,renyi,tsallis}TwoPointPotential`, `{shannon,renyi,tsallis}InducedWeight_spec` |
| [`HopfCole.lean`](Papers/arxiv_2203_00142/HopfCole.lean) | §3.4 Prop 3.3, Lemma 3.5, Eq. (3.21) | `hopfCole_bijection_iff`, `solvesDiscreteHamiltonian_iff_solvesDiscreteHopfCole`, `lemma3_1_hopfCole_zero_invariant`, `hopfCole_xiStar_zero_invariant`, `discreteHamiltonian_reduces_to_gradientDescent`, `discreteHamiltonian_reduces_to_gradientAscent`, `completeSecondOrder_reduces_to_completeFirstOrder`, `erratum_lemma3_1_counterexample`, `erratum_eqD11_0_counterexample` |
| [`AppendixManifold.lean`](Papers/arxiv_2203_00142/AppendixManifold.lean) | §2 & App. A Lemmas A.1–A.3, `𝕊²` swarm | `gradient_norm_sq_gradient_eq`, `lemma_A1`, `erratum_eqD6_counterexample`, `isL2FirstVariation_kineticPotential`, `lemma_A2`, `lemma_A2_sphere_stationary`, `lemma_A3`, `lemma_A3_sphere_witness` |

## Canonical Carriers Reused

- **Graphs**: `SimpleGraph`, `SimpleGraph.cycleGraph`, `SimpleGraph.pathGraph`, `SimpleGraph.deleteEdges`, and `⊤ : SimpleGraph V` (`Mathlib`).
- **Probability & Information Theory**: `ProbabilityTheory.IsProbDist`, `ProbabilityTheory.binaryPrior` (`PaperLib.Probability.ProbabilityMassFunction.Basic`); `InformationTheory.finiteShannonEntropy`, `InformationTheory.tsallisEntropy` (`PaperLib.InformationTheory.Entropy.Tsallis`); `InformationTheory.pmfRenyiEntropy`, `InformationTheory.pmfMinEntropy`, `InformationTheory.pmfShannonEntropy` (`PaperLib.InformationTheory.Renyi.Entropy`).
- **Analysis & ODEs**: `HasDerivAt`, `fderiv`, `gradient`, `intervalIntegral`, `LipschitzOnWith`, Grönwall bounds (`Mathlib`), global Picard–Lindelöf flows `ODE.globalSolution` (`TauCeti.Analysis.ODE.GlobalSolution`), autonomous barrier invariance `ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici` (`PaperLib.Analysis.ODE.AutonomousFlow`), and Barbalat's lemma `ODE.tendsto_zero_of_uniformContinuousOn_of_hasDerivAt` (`PaperLib.Analysis.ODE.LyapunovComparison`).
- **Riemannian Geometry**: `TauCeti.Manifold.divergence`, `TauCeti.Manifold.mgradient`, `TauCeti.Manifold.laplaceBeltrami`, `TauCeti.riemannianVolume`, and round-sphere geometry on `sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` (`TauCeti.Geometry.Manifold.Riemannian.*`).

## Source & Attribution

- **Title**: *Mean field Kuramoto models on graphs*
- **Author(s)**: Wuchen Li, Hansol Park
- **Copyright**: Copyright © 2022 Wuchen Li, Hansol Park (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.00142 (`arXiv:2203.00142v1`); arXiv math.DS (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

The following six mathematical discrepancies were found in the compiled preprint Wuchen Li and Hansol Park, *Mean field Kuramoto models on graphs* (`arXiv:2203.00142v1`, `perturbation_220301_.tex`, submitted 2022-02-28). Each entry cites the exact compiled location, a verified Lean counterexample, and the proved repair.

---

### 1. Sign of the Potential Force in Eq. (2.1) and Lemma A.1

- **Source location**: Section 2, Eq. (2.1) (`perturbation_220301_.tex`, lines 168–176) and Appendix A, Lemma A.1 (lines 1546–1555).
- **Discrepancy**: For the Hamiltonian $H(x, p) = \frac{1}{2}|p|^2 - \frac{1}{2}|\nabla U(x)|^2$, Hamilton's momentum equation is $\dot{p} = -\nabla_x H(x, p) = +\frac{1}{2}\nabla|\nabla U(x)|^2$ (which the proof itself uses at line 1562: $\dot{p} = \nabla^2 U(x)\nabla U(x)$). However, Eq. (2.1) prints the opposite sign, $\dot{p} = -\frac{1}{2}\nabla|\nabla U(x)|^2$. Under the printed minus sign, the gradient-flow invariant $p(t) = -\nabla U(x(t))$ fails to be preserved.
- **Verified counterexample**: `Papers.arxiv_2203_00142.erratum_eqD6_counterexample` (`AppendixManifold.lean`): on `EuclideanSpace ℝ (Fin 1)` with $U(x) = \frac{1}{2}\|x\|^2$, $x(t) = \cos t - \sin t$, and $p(t) = -\sin t - \cos t$, the pair $(x, p)$ solves the literal Eq. (2.1) ODE with $p(0) = -\nabla U(x(0))$, yet $p(\pi/2) \neq -\nabla U(x(\pi/2))$.
- **Repair**: Using the correct Hamiltonian equation $\dot{p} = +\frac{1}{2}\nabla|\nabla U(x)|^2$, `Papers.arxiv_2203_00142.lemma_A1` (`AppendixManifold.lean`) proves that $p(0) = -\nabla U(x(0))$ implies $p(t) = -\nabla U(x(t))$ and $\dot{x}(t) = -\nabla U(x(t))$ for all $t \ge 0$.

---

### 2. Missing Gradient-Flow Initial Condition in Proposition 3.1

- **Source location**: Section 3.2, Proposition 3.1 (`perturbation_220301_.tex`, lines 680–682).
- **Discrepancy**: Proposition 3.1 states that any solution $(\rho, S)$ of the second-order discrete Hamiltonian system Eq. (3.19) with adjacency weights Eq. (3.12) satisfies the edge-dissipation limit Eq. (3.14) ($\lim_{t\to\infty}\min(|\rho_j(t)-\rho_l(t)|, \min(\rho_j(t), \rho_l(t))) = 0$ for every edge $(j,l)\in E$). Without the gradient-flow reduction condition $S_j(0) = -\partial_j\mathcal{F}(\rho(0))$ (Eq. (3.20), line 804; Eq. (3.4), line 376), second-order Hamiltonian solutions need not reduce to the first-order gradient flow and need not satisfy Eq. (3.14).
- **Verified counterexample**: `Papers.arxiv_2203_00142.prop3_2_erratum_counterexample` (`FirstOrderGraph.lean`): on the two-vertex complete graph $K_2$ with $\kappa = 1$, $\mathcal{F}(\rho) = -\frac{1}{2}\sum_j \rho_j^2$, and $\theta(x,y) = \min(x,y)$, the trajectory $\rho(t) = (5/6, 1/6)$ and $S(t) = (t/9, t/9)$ is a global smooth solution of Eq. (3.19) on `K_2` that violates Eq. (3.14) (since $\min(|5/6 - 1/6|, \min(5/6, 1/6)) = 1/6$ identically).
- **Repair**: Adding the gradient-flow initial condition $S_j(0) = \kappa \rho_j(0)$ (or directly solving the first-order graph system Eq. (3.13)), `Papers.arxiv_2203_00142.prop3_2_repaired_reduction` and `Papers.arxiv_2203_00142.prop3_2_repaired` (`FirstOrderGraph.lean`) prove reduction to Eq. (3.13) and the edge-dissipation limit Eq. (3.14) for every edge $(j, l) \in E$.

---

### 3. Missing Factor `1/2` in the Two-Point Second-Order ODE Eq. (3.16) and Proposition 3.2

- **Source location**: Section 3.3, Eq. (3.16) and Proposition 3.2 (`perturbation_220301_.tex`, lines 691–708 and 772–778).
- **Discrepancy**: Subtracting the $\dot{S}_1$ and $\dot{S}_2$ equations in lines 691–692 yields
  $$\frac{dS}{dt} = 2\kappa^2(2r-1)\theta(r) - \frac{1}{2}\bigl(S^2 - \kappa^2(2r-1)^2\bigr)\theta'(r),$$
  matching Section 4 (line 949) and conserving the Hamiltonian $\mathcal{H} = \frac{\theta(r)}{2}(S^2 - \kappa^2(2r-1)^2)$ (Eq. (3.17)). Line 699 and Eq. (3.16) (line 706) drop the factor $\frac{1}{2}$ on the $\theta'(r)$ term. Under literal Eq. (3.16), $\mathcal{H}$ is not conserved (instead $\theta(r)^2(S^2 - \kappa^2(2r-1)^2)$ is conserved), and for $\theta(r) = (1-r)^2$ ($\alpha = 2$) solutions hit $r = 1$ in finite time instead of decaying exponentially as claimed in Eq. (3.18).
- **Verified counterexamples**: `Papers.arxiv_2203_00142.literalF151_not_conserves_hamiltonian` and `Papers.arxiv_2203_00142.literalF151_alpha_two_finite_time_hitting` (`TwoPointWitnesses.lean`): for arbitrary coupling $\kappa \in \mathbb{R}$ (in particular every $\kappa > 0$), $\theta(r) = (1-r)^2$, and initial data $(r(0), S(0)) = (1/2, 1)$ ($\mathcal{H}_0 = 1/8 > 0$), an in-domain ODE solution $(r, S)$ with $r(t) \in (0, 1)$ on $[0, T_*)$ ($T_* \in (0, 2]$) solves literal Eq. (3.16), strictly increases $\mathcal{H}$ at $T_*/2$, and hits $r(T_*) = 1$; moreover any global solution of literal Eq. (3.16) with $r(0) = 1/2$ and $S(0) > 0$ reaches $r(T) = 1$ for some $T \in (0, 2/S(0)]$.
- **Repair**: Restoring the factor $\frac{1}{2}$ (`SolvesTwoPointSecondOrder`), `Papers.arxiv_2203_00142.twoPointSecondOrder_hamiltonian_const`, `twoPointSecondOrder_pos_strictMono_tendsto_one`, `twoPointSecondOrder_pow_two_exp_decay`, `twoPointSecondOrder_pow_gt_two_alg_decay`, and `twoPointSecondOrder_pow_lt_two_finite_time` (`TwoPointDynamics.lean`, with $\kappa$-general ODE non-vacuity witnesses in `TwoPointWitnesses.lean`) prove Hamiltonian conservation and all three asymptotic regimes of Proposition 3.2 (`α = 2`, `α > 2`, and `0 < α < 2`).

---

### 4. Typo and Omitted Edge Weight $\omega_{kl}$ in Lemma 3.5

- **Source location**: Section 3.4, Lemma 3.5 (`perturbation_220301_.tex`, lines 894–903).
- **Discrepancy**: Line 897 prints $\xi_j(0) = 0\;\forall\, j, t \ge 0$ (where $\xi_j(t) = 0$ is intended), and line 901 writes the reduced $\xi^*$ equation as $\frac{d}{dt}\xi_j^* = -\sum_{(k,l)\in E} \partial^2\mathcal{F}_{jk}\theta_{kl}(\xi_k^* - \xi_l^*)$, omitting the edge weight $\omega_{kl}$ present in the discrete Hopf–Cole system Eq. (3.24) (line 848).
- **Verified counterexample**: `Papers.arxiv_2203_00142.erratum_lemma3_1_counterexample` (`HopfCole.lean`): on $K_2$ with constant edge weight $\omega_{01} = \omega_{10} = 2$, smooth `IsEdgeWeight` $\theta(x, y) = xy$, $\mathcal{F}(\rho) = -\frac{1}{2}(\rho_0^2 + \rho_1^2)$, and a global probability-simplex trajectory $\rho(t)$ starting at $\rho(0) = (3/4, 1/4)$ with $S = \rho$, $\xi \equiv 0$, and $\xi^* = -\rho$, the pair $(\xi, \xi^*)$ solves Eq. (3.24) while violating the unweighted formula at line 901 at $t = 0$ (true $\dot{\xi}^*_0(0) = -3/16$ vs. unweighted RHS $-3/32$).
- **Repair**: Including $\omega_{kl}$ (and asserting $\xi_j(t) = 0$ for all $t \ge 0$), `Papers.arxiv_2203_00142.lemma3_1_hopfCole_zero_invariant` (`HopfCole.lean`) proves the invariant subspace property and the exact reduced $\xi^*$ ODE.

---

### 5. Missing Factor `1/2` in the Least-Action Value Formula of Proposition 4.2

- **Source location**: Section 4, Proposition 4.2 (`perturbation_220301_.tex`, lines 1057–1059, proof line 1100, and the potential-form display at lines 1232–1242).
- **Discrepancy**: In the action computation at lines 1098–1100,
  $$\int_0^1 \bigl(\cosh^2(1-t) + \sinh^2(1-t)\bigr)\,dt = \int_0^1 \cosh\bigl(2(1-t)\bigr)\,dt = \frac{\sinh 2}{2},$$
  whereas line 1100 evaluates the integral as $\sinh 2$ (dropping a factor of $\frac{1}{2}$). Consequently, the true minimum action is
  $$\mathcal{A}(r_0, r_1) = \frac{\cosh 1}{2\sinh 1}(x_0^2 + x_1^2) - \frac{1}{\sinh 1}x_0 x_1 = \frac{\cosh 1}{2\sinh 1}(x_0 - x_1)^2 + \frac{\cosh 1 - 1}{\sinh 1}x_0 x_1,$$
  where $x_i = \int_{1/2}^{r_i}\theta(u)^{-1/2}\,du$, and in terms of $\mathcal{F}(r) = \frac{1}{2}x(r)^2$,
  $$\mathcal{A}(r_0, r_1) = \frac{\cosh 1}{\sinh 1}\bigl(\mathcal{F}(r_0) + \mathcal{F}(r_1)\bigr) \pm \frac{2}{\sinh 1}\sqrt{\mathcal{F}(r_0)\mathcal{F}(r_1)},$$
  rather than $\frac{\cosh 1}{\sinh 1}(x_0 - x_1)^2 + \frac{2\cosh 1 - 1}{\sinh 1}x_0 x_1$ (line 1058) and $\frac{2\cosh 1}{\sinh 1}(\mathcal{F}(r_0) + \mathcal{F}(r_1)) \pm \frac{2}{\sinh 1}\sqrt{\mathcal{F}(r_0)\mathcal{F}(r_1)}$ (lines 1235–1240). Notably, the divergence formula in Proposition 4.3, $D(r_0, r_1) = \mathcal{A}(r_0, r_1) - \frac{1}{2}\mathcal{A}(r_0, r_0) - \frac{1}{2}\mathcal{A}(r_1, r_1) = \frac{1}{2\sinh 1}(x_0 - x_1)^2$, remains unchanged because the extra symmetric diagonal term cancels.
- **Verified counterexample**: `Papers.arxiv_2203_00142.proposition_4_2_action_erratum_counterexample` (`TwoPointAction.lean`): for $\theta \equiv 1$ and $r_0 = r_1 = 3/4$, the printed formula at line 1058 strictly exceeds the action of the constant admissible path $r(t) \equiv 3/4$, so it cannot be the minimum action.
- **Repair**: `Papers.arxiv_2203_00142.xCoordAction_xBVP_eq_true`, `twoPointActionTrue_potential_form`, `proposition_4_2_explicit_solution`, and `proposition_4_3_divergence` (`TwoPointAction.lean`) establish the exact least-action value, its nonnegativity and zero locus, its expression in terms of $\mathcal{F}$, and Proposition 4.3.

---

### 6. Sign Typo in the Gradient-Ascent Initial Condition Eq. (3.21)

- **Source location**: Section 3.4, Eq. (3.21) (`perturbation_220301_.tex`, lines 807–811, `arXiv:2203.00142v1`).
- **Discrepancy**: For the gradient-ascent flow (potential $-\mathcal{F}$), lines 807–811 assert that the initial condition Eq. (3.21) reduces Eq. (3.19) to the gradient-ascent system. However, Eq. (3.21) (line 809) copies $S_j(0) = -\partial_j\mathcal{F}(\rho(0))$ verbatim from Eq. (3.20) (line 805) instead of $S_j(0) = +\partial_j\mathcal{F}(\rho(0))$ ($\xi^*_j(0) = 0$). Under the printed minus sign, Eq. (3.19) remains the gradient-descent flow with potential $+\mathcal{F}$.
- **Verified counterexample**: `Papers.arxiv_2203_00142.erratum_eqD11_0_counterexample` (`HopfCole.lean`): on $K_2$ with $\omega \equiv 1$, smooth `IsEdgeWeight` $\theta(x, y) = xy$, $\mathcal{F}(\rho) = -\frac{1}{2}(\rho_0^2 + \rho_1^2)$, and a global probability-simplex trajectory $\rho(t)$ starting at $\rho(0) = (3/4, 1/4)$, setting $S(t) = \rho(t)$ satisfies `IsProbDist (ρ t)` for all $t \ge 0$, solves Eq. (3.19), and satisfies the literal printed Eq. (3.21) condition $S_j(0) = -\partial_j\mathcal{F}(\rho(0))$, yet violates both $S_0(0) = \partial_0\mathcal{F}(\rho(0))$ and the gradient-ascent ODE for $-\mathcal{F}$ at $t = 0$ (true $\dot{\rho}_0(0) = 3/32$ vs. ascent RHS $-3/32$).
- **Repair**: Using the corrected initial condition $S_j(0) = +\partial_j\mathcal{F}(\rho(0))$, `Papers.arxiv_2203_00142.discreteHamiltonian_reduces_to_gradientAscent` (`HopfCole.lean`) proves $S_j(t) = \partial_j\mathcal{F}(\rho(t))$ for all $t \ge 0$ and reduction to the gradient-ascent flow of $-\mathcal{F}$.
