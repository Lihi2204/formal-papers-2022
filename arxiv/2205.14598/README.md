# Demand Response for Flat Nonlinear MIMO Processes using Dynamic Ramping Constraints

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, analytical models, order-reduction theorems,
and case-study structural and feasibility results from `arXiv:2205.14598v3` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source paper: Florian Joseph Baader, Philipp Althaus, André Bardow, and Manuel Dahmen,
*"Demand Response for Flat Nonlinear MIMO Processes using Dynamic Ramping Constraints"*,
`arXiv:2205.14598v3` (2022), *Computers & Chemical Engineering* 172 (2023), 108171.

---

### 1. Sign/Dominance Condition for Uniqueness in the Double-Arrhenius Equation `(14)`

- **Source location**: `ms.tex`, Section 4.3, Equation `(14)` (lines 604–608; cf.
  Equations `(S22)` and `(S24)` in `supplement.tex`, Section 3.3, lines 417–436).
- **Statement in compiled source**: After eliminating the purge flow $F_p$ between the reactor
  component balances, the reactor temperature $T_1$ satisfies an implicit equation of the form
  $$0 = b_0 + b_1 e^{-\frac{E_1}{R T_1}} + b_2 e^{-\frac{E_2}{R T_1}},$$
  followed by the remark: *"The implicit Equation (14) has a unique solution for the temperature,
  as the exponential functions are monotonic."*
- **Note**: For $E_1, E_2, R > 0$, each map $T_1 \mapsto e^{-E_i / (R T_1)}$ is
  strictly increasing on $(0, \infty)$, so their linear combination is globally strictly monotonic
  when $b_1$ and $b_2$ share the same sign (`Papers.arxiv_2205_14598.doubleArrhenius_unique_of_same_sign`).
  When $b_1$ and $b_2$ have opposite signs ($b_1 b_2 < 0$) — which occurs in the eliminated CSTR
  residual `reactorPsi` of the case study — a sum of oppositely signed increasing exponentials need
  not be monotonic on $(0, \infty)$ or even on $[410, 460]$. Specifically, for the exact case-study
  constants $(E_1, E_2, R) = (5 \times 10^4, 6 \times 10^4, 8.314)$ from Table S1, there exist
  explicit real parameters $(b_0, b_1, b_2)$ with $b_1 b_2 < 0$ for which both $T_1 = 420 \in [410, 460]$
  and $T_1 = 450 \in [410, 460]$ solve Equation `(14)`:
  - Counterexample theorem:
    `Papers.arxiv_2205_14598.doubleArrhenius_two_roots_counterexample`
    (`Papers/arxiv_2205_14598/ReactorBacktransformation.lean`).
- **Formalization**: On any compact positive temperature interval $[T_{\min}, T_{\max}] \subset (0, \infty)$,
  Equation `(14)` has at most one root whenever the derivative numerator
  $b_1 E_1 e^{-E_1/(R T_1)} + b_2 E_2 e^{-E_2/(R T_1)}$ maintains strict constant sign across
  $[T_{\min}, T_{\max}]$:
  - Repaired uniqueness theorems:
    `Papers.arxiv_2205_14598.doubleArrhenius_unique_on_Icc_of_deriv_pos` and
    `Papers.arxiv_2205_14598.doubleArrhenius_unique_on_Icc_of_deriv_neg`.
  - Case-study verification on $[410, 460]$:
    `Papers.arxiv_2205_14598.caseStudy_reactorPsi_deriv_neg_on_tableS4` and
    `Papers.arxiv_2205_14598.caseStudy_reactorPsi_unique_on_tableS4` confirm that across
    $c_{A1}(\rho) = a_0 + a_1 \rho \in [0.40, 0.44]$ on `caseStudySimProcess` (including linear
    operating strategies with $a_1 \ne 0$), the $E_1$ Arrhenius derivative term strictly dominates
    the opposite-sign $E_2$ term throughout $T_1 \in [410, 460]$, establishing uniqueness of $T_1$
    on the physical operating range.

---

### 2. Table S1 Parameter Values vs. Steady-State Problem `(P_s)` Feasibility

- **Source location**: `supplement.tex`, Section 3.1, Table S1 (lines 244–271), Section 3.2,
  Steady-State Problem `(P_s)` (`(P_sa)`–`(P_sf)`, lines 313–348), and Table S4 (lines 326–342);
  cf. `ms.tex`, lines 590–597 and Figure 9.
- **Statement in compiled source**: Section 3.2 states that steady-state problem `(P_s)` (`0 = f(x, u, ρ)`
  with $(c_{A2}, c_{B2}, T_2) = (0.4539, 0.4610, 455)$ and state/input bounds from Table S4) admits
  feasible steady-state solutions over $\rho \in [4.2, 6.3]$, while Table S1 lists
  $k_1 = k_2 = 3.21 \times 10^6\text{ h}^{-1}$ and relative volatilities
  $\alpha_A = 0.5$, $\alpha_B = 0.25$, $\alpha_C = 1$.
- **Note**: Under the literal numbers printed in Table S1 (`tableS1Process`),
  $\alpha_A < \alpha_C$ makes component $A$ less volatile than $C$ in the flash vapor–liquid
  equilibrium (`c_{Av}^{\mathrm{nom}} = 0.22695 / 0.4273 > 0.4539 = c_{A2}^{\mathrm{nom}}`), forcing
  every flash steady state with $\rho > 0$ and $F_B \ge 0$ to satisfy $c_{A1} > c_{A2}^{\mathrm{nom}} = 0.4539$
  (whereas Figure 9 displays $c_{A1} < c_{A2}^{\mathrm{nom}}$). Combining $c_{A1} > 0.4539$ with
  $T_1 \ge 410\text{ K}$ and $k_1 = 3.21 \times 10^6\text{ h}^{-1}$ yields a minimum reaction
  consumption $V_1 r_1(c_{A1}, T_1) > 7.9\text{ m}^3/\text{h}$, strictly exceeding the maximum
  fresh-feed supply $\rho (1 - c_{A1}) + F_p (1 - c_{A2}^{\mathrm{nom}}) \le 7.80923\text{ m}^3/\text{h}$
  permitted by Table S4 ($\rho \le 6.3$, $F_p \le 8$, $F_B \ge 0$). Hence `(P_s)` has no feasible
  solution under the literal Table S1 parameter tuple:
  - Infeasibility theorems:
    `Papers.arxiv_2205_14598.tableS1Process_steadyState_cA1_gt` and
    `Papers.arxiv_2205_14598.not_exists_steadyState_tableS1Process`
    (`Papers/arxiv_2205_14598/ReactorSeparator.lean`).
- **Formalization**: Parameterizing the 6-state CSTR–flash model over `ReactorProcess` and evaluating
  `(P_s)` at `caseStudySimProcess` ($k_1 = k_2 = 3.21 \times 10^5\text{ h}^{-1}$ and inverted
  volatilities $\alpha_A = 2$, $\alpha_B = 4$, $\alpha_C = 1$, matching $c_{A1} \approx 0.426 < c_{A2}^{\mathrm{nom}}$,
  $c_{B1} \approx 0.500$, and $T_1 \in [440, 445]\text{ K}$ in Figure 9) restores feasibility of
  `(P_s)` within all Table S4 bounds as well as the 4-path Jacobian influence cover and Table S3
  prolonged Jacobian structural solvability:
  - Repaired feasibility theorems:
    `Papers.arxiv_2205_14598.exists_steadyState_caseStudySimProcess_at_ρNom`,
    `Papers.arxiv_2205_14598.exists_steadyState_caseStudySimProcess`,
    `Papers.arxiv_2205_14598.caseStudy_steadyState_isInputOutputPathCover`, and
    `Papers.arxiv_2205_14598.caseStudy_steadyState_prolongedJacobian_isStructurallySolvable`
    (`Papers/arxiv_2205_14598/ReactorSeparator.lean`).

## Source & Attribution

- **Title**: *Demand Response for Flat Nonlinear MIMO Processes using Dynamic Ramping Constraints*
- **Author(s)**: Florian Joseph Baader, Philipp Althaus, André Bardow, Manuel Dahmen
- **Copyright**: Copyright © 2022 Florian Joseph Baader, Philipp Althaus, André Bardow, Manuel Dahmen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.14598 (`arXiv:2205.14598v3`); DOI: https://doi.org/10.1016/j.compchemeng.2023.108171; *Computers & Chemical Engineering* 172 (2023), 108171
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: Covers all mathematical definitions, equations, structural criteria,
  and analytical claims across `ms.tex` (Sections 1–5) and `supplement.tex` (Sections 1–3.5),
  including the continuous-time simultaneous scheduling problem `(P)` (`(Pa)`–`(Ph)` and
  `(DRCa)`–`(DRCd)`), conservative piecewise-affine (PWA) bound monotonicity, 4-segment binary
  Big-$M$ PWA ramping and heat-demand formulations `(S28)`–`(S31)`, differentially flat MIMO
  backtransformations and Faà di Bruno operating-strategy order reduction (both single-rate
  `reducedTraj_of_activeOrders_solves_nonlinearMIMO_and_boxBounds` with active derivative order
  $\delta \le \max(\beta, \zeta)$ and common-order specialization), row-bound inversions `(9)`–`(10)`
  and convex/concave envelopes, linear scale-bridging model equivalence `(11)`–`(13)`, coupled
  two-production-rate reduction `(18)`–`(19)` (`twoRateGenReducedTraj_solves_ODE_and_boxBounds` with
  bivariate strategies $\pi_k(\rho_1, \rho_2)$ and distinct per-rate orders $\delta_1, \delta_2$, as
  well as decoupled single-rate specialization), Supplementary Information analytical models `(E)`
  and `(IM)` (including the exact two-disconnected-intervals characterization), and the 6-state,
  4-input CSTR–flash reactor-separator case study (Figure 6 Jacobian influence digraph cover,
  Table S3 `13 × 13` symbolic Lie-derivative Jacobian `reactorProlongedMap` sparsity and structural
  solvability, steady-state `(P_s)` analysis, explicit algebraic backtransformations `(S14)`–`(S27)`,
  Equation `(14)` uniqueness analysis, Table 1 structural dependencies, Equations `(15)`–`(17)`
  second-order dynamic ramping, and Section 4.4 multi-energy system discretization counts).
- **Empirical / external data boundary**: Numerical black-box solver trajectories, heuristic
  regression fits, and timing figures produced externally by Pyomo, BARON, SciPy, and Gurobi
  (e.g., sampled $51 \times 51$ regression coefficients attaining $95\%$ empirical mean coverage,
  $11 \times 11 \times 11$ heat-demand regression error percentages, and specific day-ahead schedule
  cost savings in Figures 7–11), together with the unprinted hourly SMARD electricity prices,
  HECI heat/electricity demand time series, and numerical PWA regression coefficients omitted from
  the manuscript, are empirical/external data rather than mathematical theorems; `caseStudyProblem`
  pairs the exact Table S4 production-rate bounds and Table S5 converter efficiencies/capacities
  (`caseStudyUnits`) with synthetic placeholder prices, inflexible demands, and 4-segment PWA
  coefficients, while the underlying mathematical structures, Big-$M$ indicator exactness, coverage
  ratio bounds, collocation/binary variable counts, and ODE trajectory reconstructions are formalized.
- **Statement discrepancies**: Two mathematical statement discrepancies in `arXiv:2205.14598v3`
  (the opposite-sign regime of the double-Arrhenius Equation `(14)` and the printed parameter values
  in Table S1 relative to steady-state problem `(P_s)`) are documented with compiling
  counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `PaperLib/Optimization/Control/DifferentialFlatness.lean` | Reusable control-theoretic foundations: controlled ODE solutions (`Dynamics.IsControlledODESolOn`), box constraints, scalar and MIMO integrator chains, jets and algebraic Faà di Bruno composition polynomials (`Dynamics.faaDiBrunoJet`), parameterized flat backtransformations (`Dynamics.IsFlatBacktransformationOn`), jet-dimension rank obstructions, Jacobian influence digraphs (`Digraph.jacobianInfluenceDigraph`), vertex-disjoint input–output path covers (`Digraph.IsInputOutputPathCover`), and matrix structural solvability (`Matrix.IsStructurallySolvable`). |
| `Papers/arxiv_2205_14598/Defs.lean` | Shared paper carriers and predicates inside `namespace Papers.arxiv_2205_14598`: `EnergyConverter`, `SchedulingProblem`, `SchedulingTrajectory`, `(Pa)`–`(Ph)` and `(DRCa)`–`(DRCd)` predicates, `IsConservativeBound`, `rampingCoverage`, `IsFlatMIMOProcessOn`, `transformedStateVec`, `rampingStateVec`, `IsNominalStrategy`, `operatingStrategyStateJet`, `operatingStrategyJet`, `reducedStateMap`, and `reducedInputMap`. |
| `Papers/arxiv_2205_14598/Scheduling.lean` | Section 2 & SI Sections 3.4–3.5: static vs. order-1 dynamic ramping, storage and cumulative energy-cost integral laws, part-load disjunction, conservative feasible-set and optimal-value monotonicity, 4-segment Big-$M$ binary PWA ramping `(S28)`–`(S29)` and 4-segment PWA process heat demand `(S30)` sharing $z_{\dot{\rho}}$, and the 6-unit multi-energy case study (`caseStudyProblem` with exact Table S5 units / Table S4 rate bounds and synthetic external prices/demands/PWA fits; `144` collocation points and `216` MILP binaries). |
| `Papers/arxiv_2205_14598/FlatnessReduction.lean` | Sections 3.1–3.2: input Fréchet injectivity `(5c)`, transformed state dimension and integrator chains `(6)`–`(8)`, differential-independence obstructions, general active-order Faà di Bruno operating-strategy reduction (`reducedTraj_of_activeOrders_solves_nonlinearMIMO_and_boxBounds`, `flatMIMO_strictOrderDrop_example`, and `reducedTraj_solves_nonlinearMIMO_and_boxBounds`), monotone/antitone row-bound inversions `(9)`–`(10)`, and convex/concave joint envelopes. |
| `Papers/arxiv_2205_14598/ScaleBridging.lean` | Section 3.3 & Section 5: exact equivalence between linear scale-bridging models `(11)`–`(13)` and first-order affine dynamic ramping (`sbm_iff_linearDRC`), conservatism and strict generality of two-parameter affine bounds, coupled two-production-rate bivariate flat reduction with distinct per-rate orders `(18)`–`(19)` (`twoRateGenReducedTraj_solves_ODE_and_boxBounds`, `twoRate_bivariate_distinctOrders_solves_ode`), and channel-wise specialization (`twoRateReducedTraj_solves_ODE_and_boxBounds`). |
| `Papers/arxiv_2205_14598/IllustrativeProcesses.lean` | SI Sections 1–2: linear 3-state 2-input Example `(E)` (exact 7-edge Fréchet influence digraph, path-cover failure/success, Table S2 `6 × 6` structural solvability and Jacobian determinant `-9`, flat backtransformation `(S1)`–`(S3)`) and quadratic 3-state 2-input Illustrative Model `(IM)` (`(S4)`–`(S6)` and exact two-disconnected-intervals characterization). |
| `Papers/arxiv_2205_14598/ReactorDefs.lean` | Section 4 & SI Section 3.1: `ReactorProcess`, `tableS1Process`, `caseStudySimProcess`, `ReactorBounds`, `tableS4Bounds`, flash vapor–liquid equilibrium (`flashDenom`, `vaporCAv`, `vaporCBv`), Arrhenius reaction rates, and the 6-state CSTR–flash vector field `reactorRHS` (`(S7)`–`(S12)`). |
| `Papers/arxiv_2205_14598/ReactorSeparator.lean` | Sections 4.1–4.2 & SI Sections 3.1–3.2: Figure 6 Jacobian influence sparsity and 4-path input–output cover (`reactor_isInputOutputPathCover`), symbolic Lie-differentiated prolonged map `reactorProlongedMap` sparsity and `13 × 13` Fréchet Jacobian structural solvability (`reactorProlongedMap_fderiv_zero_of_tableS3_zero`, `reactorProlongedMap_eq_prolonged_derivs`, `reactorProlongedMap_jacobian_isStructurallySolvable`, `caseStudy_steadyState_prolongedJacobian_isStructurallySolvable`, `tableS3Incidence_isStructurallySolvable`), steady-state `(P_s)` infeasibility under literal Table S1 parameters, and IVT steady-state feasibility under `caseStudySimProcess`. |
| `Papers/arxiv_2205_14598/ReactorBacktransformation.lean` | Sections 4.3–4.4 & SI Sections 3.3–3.4: explicit algebraic backtransformations `(S14)`–`(S25)` (`reactorCA1`, `reactorFB`, `reactorCB1`, `reactorQ2`, `reactorFp`, `reactorPsi`, `reactorQ1`), full 6-state ODE trajectory reconstruction (`reactor_operatingStrategy_solves_ode`), Table 1 structural dependencies, Equation `(14)` same-sign uniqueness, opposite-sign two-root counterexample, and `[410, 460]` derivative-dominance uniqueness, `(S26)`–`(S27)` rate-limit inversions, and Equations `(15)`–`(17)` second-order DRC soundness and minimum-time ramp bounds. |
