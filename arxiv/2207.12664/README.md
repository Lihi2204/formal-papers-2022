# Communication-Censored-ADMM for Electric Vehicle Charging in Unbalanced Distribution Grids

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Abhishek Bhardwaj, Wilhiam de Carvalho, Nanduni Nimalsiri, Elizabeth Ratnam, and Norak Rin, *"Communication-Censored-ADMM for Electric Vehicle Charging in Unbalanced Distribution Grids"* (`arXiv:2207.12664v1`, 2022).

## Source & Attribution

- **Title**: *Communication-Censored-ADMM for Electric Vehicle Charging in Unbalanced Distribution Grids*
- **Author(s)**: Abhishek Bhardwaj, Wilhiam de Carvalho, Nanduni Nimalsiri, Elizabeth Ratnam, Norak Rin
- **Copyright**: Copyright © 2022 Abhishek Bhardwaj, Wilhiam de Carvalho, Nanduni Nimalsiri, Elizabeth Ratnam, Norak Rin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.12664 (`arXiv:2207.12664v1`); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source coverage**: All mathematical definitions, optimization formulations `(P1)`–`(P3)`, propositions, Algorithm 1 (CC-ADMM), minimax local-update reformulation, Remark `comms-robust`, and the mathematical specification and convergence instantiations of the Section 5 case study (Examples 1 and 2) in the compiled manuscript (`main.tex`, lines 1–1798) are formalized inside `namespace Papers.arxiv_2207_12664`.
- **Empirical simulation note**: The manuscript's Section 5 simulation trajectories and plots (Figures 4–7, which report numerical outputs from an external GitHub repository using randomly drawn customer battery parameters) are empirical numerical experiments rather than mathematical theorems; the formalization captures the exact feeder impedances, horizon, charger constants, communication graph topologies (`K_{150}` and a 70-regular connected circulant graph on 150 EVs), fault-tolerance remarks, and end-to-end convergence guarantees, while empirical plot reproduction lies outside formal proof scope.
- **Repaired source discrepancies**: Four minor mathematical errata identified in `arXiv:2207.12664v1` are each witnessed by a formal counterexample in `Papers.arxiv_2207_12664.Errata` and repaired in the main development; see [Formalization Notes](#formalization-notes) for exact citations and details.

## Module Map

### Supporting Reusable Modules (`PaperLib`)

- `PaperLib.Optimization.FirstOrder.GraphLaplacianOperators`: Degree, Laplacian, signless Laplacian, and oriented incidence operators on finite simple graphs over Hilbert spaces.
- `PaperLib.Optimization.FirstOrder.CensoredConsensusStep`: Communication-censored consensus ADMM iterate structure, primal/censoring/dual update step, consensus KKT characterization, and Lyapunov potential.
- `PaperLib.Optimization.FirstOrder.CensoredConsensusAdmm`: Global convergence of communication-censored consensus ADMM for proper closed convex objectives on connected finite graphs (`Optimization.tendsto_ccAdmmIter`).

### Paper Modules (`Papers/arxiv_2207_12664/`)

- `Papers/arxiv_2207_12664.lean`: Top-level export module re-exporting all eight paper submodules.
- `Papers/arxiv_2207_12664/EVBattery.lean`: `EVCharger`, physical active/reactive/SoC/availability/inverter constraints, compactness and convexity of `evFeasibleSet` (Proposition `P:compact`), and strict convexity of `evOperationCost`.
- `Papers/arxiv_2207_12664/DistributionGrid.lean`: Three-phase unbalanced radial feeder `RadialFeeder`, common-path impedance, LinDistFlow voltage sensitivity relation (repaired `+ D P + E Q` sign), multi-period block-diagonal power flow, and stacked voltage inequality matrices `Γ_n`, `Ξ_n`, `w`.
- `Papers/arxiv_2207_12664/PrimalProblem.lean`: Primal EV charging problem `(P1)`, ADMM slack-variable reformulation `(P2)`, Weierstrass existence of `(P1)` optima, and primal equivalence (`p1Optimal_iff_exists_p2Optimal`).
- `Papers/arxiv_2207_12664/DualConsensus.lean`: Conjugate dual functions `dualPhi` and `dualNodeObj`, properness, convexity, lower semicontinuity, consensus dual problem `(P3)`, and equivalence with graph-consensus minimization.
- `Papers/arxiv_2207_12664/SlaterDuality.lean`: Weak duality between `(P1)` and `(P3)`, Slater's strict voltage-feasibility condition `HasP1Slater`, strong duality, and consensus KKT attainment (`exists_consensusKKT_of_hasP1Slater`).
- `Papers/arxiv_2207_12664/CensoredAdmm.lean`: Censoring function and geometric threshold, Algorithm 1 (`evCcAdmmIter`), zero-censoring benchmark (`evCcAdmmIter_zeroCensoring_xHat_eq_x`), global convergence (`tendsto_evCcAdmmIter_of_isConsensusKKT`, `tendsto_evCcAdmmIter_of_hasP1Slater`), and the minimax local dual update (`exists_minimax_primalUpdate`, repaired with `4 c |N_n|`).
- `Papers/arxiv_2207_12664/CaseStudy.lean`: Section 5 unbalanced two-node three-phase feeder (`T = 48`, `Δ = 0.5`, `N = 150`, 50 EVs per phase, `c = 100`), Example 1 (`K_{150}`), Example 2 (70-regular connected circulant graph on 150 EVs), Remark `comms-robust` vertex-deletion connectivity, and concrete joint non-vacuity and convergence witnesses.
- `Papers/arxiv_2207_12664/Errata.lean`: Four formal counterexample theorems for the source manuscript errata logged in [Formalization Notes](#formalization-notes).

## Key Formalized Results

| Manuscript Item (`arXiv:2207.12664v1`) | Lean Declaration (`Papers.arxiv_2207_12664.*`) |
| --- | --- |
| Proposition `P:compact` (`main.tex:956`) | `isCompact_evFeasibleSet`, `convex_evFeasibleSet` |
| Power-flow equation `eq:power_flow` (`main.tex:1229`) | `linDistFlowVoltage_eq_add_sensitivity`, `concatVoltage_eq_sum_blockDiag`, `voltageBounded_iff_gamma_xi_le_w` |
| Primal equivalence Proposition (`main.tex:1428`) | `p1Optimal_iff_exists_p2Optimal` |
| Consensus dual reformulation `(P3)` (`main.tex:1443`) | `isP3Feasible_iff_const_of_connected`, `isP3Optimal_iff_isConsensusMin` |
| Algorithm 1 (CC-ADMM) (`main.tex:1570`) | `evCcAdmmIter`, `evCcAdmmIter_x_succ`, `evCcAdmmIter_xHat_succ`, `evCcAdmmIter_nu_succ`, `evCcAdmmIter_zeroCensoring_xHat_eq_x` |
| Convergence Proposition (`main.tex:1607`, repaired) | `tendsto_evCcAdmmIter_of_isConsensusKKT`, `tendsto_evCcAdmmIter_of_hasP1Slater` |
| Minimax local update `eq:lambda_sol`–`eq:lambda_sol2` (`main.tex:1636`, repaired) | `exists_minimax_primalUpdate` |
| Remark `comms-robust` (`main.tex:1655`) | `example1Graph_deleteVert_connected`, `example2Graph_deleteVert_connected` |
| Section 5 Examples 1 & 2 (`main.tex:1680`, `1707`) | `example1_ccAdmm_converges`, `example2_ccAdmm_converges`, `example1_concrete_convergence`, `example2_concrete_convergence` |

## Formalization Notes

This note documents four repairable mathematical discrepancies identified in the compiled LaTeX source of Abhishek Bhardwaj, Wilhiam de Carvalho, Nanduni Nimalsiri, Elizabeth Ratnam, and Norak Rin, *"Communication-Censored-ADMM for Electric Vehicle Charging in Unbalanced Distribution Grids"* (`arXiv:2207.12664v1`, `main.tex`, lines 1–1798). Every discrepancy below is witnessed by a formal counterexample proved under standard Lean axioms in `Papers/arxiv_2207_12664/Errata.lean` and repaired in the main development.

### 1. Sign Discrepancy in Single-Period Sensitivity Power Flow

- **Location**: `main.tex:1199` (`arXiv:2207.12664v1`).
- **Manuscript statement**: After defining $D := -R\Theta$ and $E := -X\Theta$ (`main.tex:1186`), the manuscript writes the single-period LinDistFlow equation as
  $$\mathbf{V}(t) = \widetilde{\mathbf{V}}(t) - D\mathcal{P}(t) - E\mathcal{Q}(t).$$
- **Issue**: Because $D$ and $E$ already absorb the negative signs from $\mathbf{V}(t) = \widetilde{\mathbf{V}}(t) - R\Theta\mathcal{P}(t) - X\Theta\mathcal{Q}(t)$, subtracting $D\mathcal{P}(t)$ and $E\mathcal{Q}(t)$ double-negates the EV voltage sensitivity terms (reversing the sign of the voltage drop). The subsequent multi-period equation `\eqref{eq:power_flow}` (`main.tex:1229`) uses the correct plus sign.
- **Formal counterexample**: `Papers.arxiv_2207_12664.erratum_linDistFlow_sign_counterexample` (`Papers/arxiv_2207_12664/Errata.lean`).
- **Repair**: Formalized with the exact identity $\mathbf{V}(t) = \widetilde{\mathbf{V}}(t) + D\mathcal{P}(t) + E\mathcal{Q}(t)$ in `Papers.arxiv_2207_12664.linDistFlowVoltage_eq_add_sensitivity` (`Papers/arxiv_2207_12664/DistributionGrid.lean`), matching `\eqref{eq:power_flow}`.

### 2. Remark After Assumption 2 Overstates Existence of `(P2)` Optima

- **Location**: Remark following Assumption 2, `main.tex:1468-1470` (`arXiv:2207.12664v1`).
- **Manuscript statement**: *"Note that as long as the feasibility sets $\mathcal{F}_n$ `\eqref{eq:feasible_set}` are non-empty, an optimal solution to `\eqref{eq:EVmodel_ADMM}` exists."*
- **Issue**: Nonemptiness of each individual EV local set $\mathcal{F}_n$ does not guarantee that the global coupled nodal voltage constraints $\sum_{n=1}^N (\Gamma_n p_n + \Xi_n q_n) \le w$ are jointly feasible. Even with strictly positive $\Delta$, $v_0$, prices, regularization coefficients $\kappa_n > 0$, and $v_{\min} < v_{\max}$, incompatible voltage limits render `(P2)` infeasible.
- **Formal counterexample**: `Papers.arxiv_2207_12664.erratum_remark_nonempty_Fn_not_imply_p2Optimal` (`Papers/arxiv_2207_12664/Errata.lean`).
- **Repair**: Existence of a `(P1)` (and equivalently `(P2)`) optimal solution requires joint primal feasibility (there exists a profile in $\prod_n \mathcal{F}_n$ satisfying the coupled voltage bounds), proved in `Papers.arxiv_2207_12664.exists_isP1Optimal_of_feasible` and `Papers.arxiv_2207_12664.p1Optimal_iff_exists_p2Optimal` (`Papers/arxiv_2207_12664/PrimalProblem.lean`).

### 3. Missing Slater Constraint Qualification for Dual Attainment and Convergence

- **Location**: Convergence Proposition, `main.tex:1607-1619` (citing Assumption 1 `\label{ass1}` at `main.tex:1382` and Assumption 2 `\label{ass2}` at `main.tex:1464`, `arXiv:2207.12664v1`).
- **Manuscript statement**: Under Assumption 1 (connected communication graph) and Assumption 2 (existence of an optimal solution to `(P2)`), Algorithm 1 is claimed to converge to an optimal solution of the dual consensus problem `(P3)`.
- **Issue**: Because the EV local feasible sets $\mathcal{F}_n$ include quadratic inverter-capacity disks $p_n(t)^2 + q_n(t)^2 \le \overline{s}_n^2$, the feasible region is not polyhedral. When the coupled linear voltage constraint is tangent to the circular boundary without a strictly feasible interior point, strong duality can fail to attain a finite dual multiplier: `(P2)` can have a unique optimal solution over a connected graph (`K_2`) with all strictly positive problem parameters ($\kappa_n = 10^{-4} > 0$, $v_{\min} < v_{\max}$, positive prices), while `(P3)` has no optimal solution (its objective is strictly positive everywhere with infimum `0`).
- **Formal counterexample**: `Papers.arxiv_2207_12664.erratum_ass1_ass2_not_imply_p3Optimal` (`Papers/arxiv_2207_12664/Errata.lean`).
- **Repair**: Adding Slater's strict voltage-feasibility condition (`Papers.arxiv_2207_12664.HasP1Slater`) guarantees strong duality, existence of a finite consensus KKT pair for `(P3)` (`Papers.arxiv_2207_12664.exists_consensusKKT_of_hasP1Slater`), and global convergence of Algorithm 1 (`Papers.arxiv_2207_12664.tendsto_evCcAdmmIter_of_hasP1Slater`). Convergence also holds directly from any consensus KKT pair (`Papers.arxiv_2207_12664.tendsto_evCcAdmmIter_of_isConsensusKKT`).

### 4. Missing Neighborhood Subscript in the Minimax Outer Subproblem `eq:lambda_sol2`

- **Location**: Equation `\eqref{eq:lambda_sol2}`, `main.tex:1643-1646` (`arXiv:2207.12664v1`).
- **Manuscript statement**: Substituting the inner optimality condition $2c|\mathcal{N}_n|\boldsymbol{\lambda}_n^k = \mathbf{y}$ (`\eqref{eq:lambda_sol}`, `main.tex:1636`) into the saddle-point objective, the manuscript writes the outer minimization over $\mathbf{u}_n$ as
  $$\mathbf{u}_n^k = \arg\min_{\mathbf{u}} \left\{ f_n(\mathbf{u}) + \frac{1}{4c|\mathcal{N}|}\|\mathbf{y}\|^2 \right\}.$$
- **Issue**: Completing the square in $\min_{\boldsymbol{\lambda}_n} \left( c|\mathcal{N}_n|\|\boldsymbol{\lambda}_n\|^2 - \langle \mathbf{y}, \boldsymbol{\lambda}_n \rangle \right)$ produces the quadratic term $-\frac{1}{4c|\mathcal{N}_n|}\|\mathbf{y}\|^2$, so the outer maximization (rewritten as minimization) requires the local neighbor count $|\mathcal{N}_n|$, not the total customer count $|\mathcal{N}|$. Whenever $|\mathcal{N}_n| \neq |\mathcal{N}|$ (which always holds for every simple graph since $n \notin \mathcal{N}_n$, so $|\mathcal{N}_n| \le |\mathcal{N}| - 1$), replacing $|\mathcal{N}_n|$ by $|\mathcal{N}|$ changes the minimizer $\mathbf{u}_n^k$ and yields a wrong dual iterate via `\eqref{eq:lambda_sol}`.
- **Formal counterexample**: `Papers.arxiv_2207_12664.erratum_eq_lambda_sol2_cardinality_mismatch` (`Papers/arxiv_2207_12664/Errata.lean`).
- **Repair**: Formalized with the exact denominator $4c|\mathcal{N}_n|$ (`4 * c * (G.degree n : ℝ)`) in `Papers.arxiv_2207_12664.minimaxOuterObj` and `Papers.arxiv_2207_12664.exists_minimax_primalUpdate` (`Papers/arxiv_2207_12664/CensoredAdmm.lean`), proving exact recovery of `Optimization.ccAdmmPrimalUpdate`.
