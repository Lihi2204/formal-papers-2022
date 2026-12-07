# Configuration-Constrained Tube MPC (`arXiv:2208.12554`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The source paper (`arXiv:2208.12554`) contains three minor statement discrepancies noted below, each accompanied by a formal counterexample on a concrete one-dimensional linear control system satisfying all standing assumptions and an amended statement proved under standard Lean axioms, as well as a proof-structure note for Appendix A.

### 1. Strict Positivity $\sigma > 0$ in Lemma 2 (`lem::gamma`, lines 902–920)

- **Source location**: Section 4.2, Assumption 1 (`ass::contractive`, lines 860–866) and Lemma 2 (`lem::gamma`, `eq::gamma`, lines 902–920) of `arXiv:2208.12554`.
- **Note**: Assumption 1 requires $P(Y, \sigma) \subseteq \mathbb{X}$ to be an entirely simple, $\beta$-contractive polytope with $\beta < 1$ (and naturally $\beta \ge 0$ so that $\beta P(Y, \sigma) = P(Y, \beta \sigma)$), and Lemma 2 assumes $y_{\mathrm{s}} \le \sigma$ and $(y_{\mathrm{s}}, y_{\mathrm{s}}) \in \mathcal{F}$, claiming that
  $$\gamma \coloneqq \min_{\gamma' \ge 0} \{\gamma' \mid \gamma'(\sigma - y_{\mathrm{s}}) \ge \beta \sigma - y_{\mathrm{s}}\}$$
  satisfies $\gamma < 1$. Without requiring $\sigma > 0$ componentwise (equivalently $0 \in \mathrm{int}\, P(Y, \sigma)$), $\beta \sigma_i < \sigma_i$ need not hold when $\sigma_i \le 0$:
  1. If $\sigma_i < 0$ (so $0 \notin P(Y, \sigma)$), then $\beta \sigma_i > \sigma_i$ for $\beta \in [0, 1)$; at any component with $y_{\mathrm{s}, i} = \sigma_i < 0$, the constraint $\gamma'(\sigma_i - y_{\mathrm{s}, i}) \ge \beta \sigma_i - y_{\mathrm{s}, i}$ reduces to $0 \ge (\beta - 1)\sigma_i > 0$, making (`eq::gamma`) infeasible.
  2. Even if $0 \in P(Y, \sigma)$ ($\sigma \ge 0$) with $0 \in \partial P(Y, \sigma)$ ($\sigma_i = 0$ and $y_{\mathrm{s}, i} < 0$), the $i$-th constraint becomes $\gamma'(-y_{\mathrm{s}, i}) \ge -y_{\mathrm{s}, i}$, forcing $\gamma' \ge 1$ and $\gamma = 1$.
- **Lean counterexamples**: `Papers.arxiv_2208_12554.errata_lemma_gamma_infeasible_without_pos_sigma` and `Papers.arxiv_2208_12554.errata_lemma_gamma_ge_one_at_zero_sigma` in `Papers/arxiv_2208_12554/ErrataCounterexamples.lean` (with $Y = [1, -1]^\top$, $\overline{A}_1 = 0$, $\overline{B}_1 = 1$, $C = 0$, $\mathbb{W} = \{0\}$, $\beta = 1/2$).
- **Formalized statement**: Adding componentwise strict positivity `hσ_pos : ∀ i, 0 < σ i` (together with `0 ≤ β` in `IsContractiveTemplate`), `contractionRate_mem_and_lt_one` and `exists_exponentially_convergent_tube` in `Papers/arxiv_2208_12554/PolytopicTubes.lean` establish $0 \le \gamma < 1$ and $\gamma$-exponential convergence.

### 2. Dual Multiplier Dimension in Assumption 2 (`ass::regular`, line 1028) and First-Argument Positive Definiteness of $R(y, y^+)$ (`eq::RDEF`, lines 1031–1035)

- **Source location**: Section 5.2, equation (`eq::steady`, line 1021), Assumption 2 (`ass::regular`, lines 1026–1029), and equation (`eq::RDEF`, lines 1031–1035) of `arXiv:2208.12554`.
- **Note**:
  1. In (`eq::steady`), the equality constraint $y = y^+$ equates two parameter vectors in $\mathbb{R}^m$, and (`eq::RDEF`) forms the inner product $\lambda^\top (y - y^+)$; writing $\lambda \in \mathbb{R}^{n_x}$ in Assumption 2 is a typographical dimension mismatch for $\lambda \in \mathbb{R}^m$.
  2. Following (`eq::RDEF`), the text remarks that $R(y, y^+) \coloneqq V(y, y^+) + \lambda^\top(y - y^+) - V_{\mathrm{s}}$ is "positive definite with respect to the point $(y_{\mathrm{s}}, y_{\mathrm{s}})$." Because the stage cost $\ell(y, u)$ does not penalize $y^+$ directly, when $\lambda = 0$ and $(y_{\mathrm{s}}, u_{\mathrm{s}})$ is unconstrained at $y^+ > y_{\mathrm{s}}$, one can have $R(y_{\mathrm{s}}, y^+) = 0$ for $y^+ \neq y_{\mathrm{s}}$. However, $R(y, y^+) \ge 0$ for all $(y, y^+)$ and $R(y, y^+) = 0 \implies y = y_{\mathrm{s}}$, which is the exact property used in the proofs of Theorem 3 (line 1091) and Theorem 4 (line 1273).
- **Lean counterexample**: `Papers.arxiv_2208_12554.errata_rotatedCost_zero_off_diagonal` in `Papers/arxiv_2208_12554/ErrataCounterexamples.lean` exhibits a system satisfying Assumptions 1 and 2, $\sigma > 0$, $y_{\mathrm{s}} \le \sigma$, and strict convexity of $\ell$ for which $R(y_{\mathrm{s}}, y^+) = 0$ at $y^+ = (2, 2)^\top \neq (1, 1)^\top = y_{\mathrm{s}}$.
- **Formalized statement**: `IsRegularSteadyState` in `Papers/arxiv_2208_12554/TerminalLyapunov.lean` types `lam : Fin m → ℝ`, and `rotatedCost_nonneg`, `rotatedCost_self_eq_zero`, and `rotatedCost_eq_zero_imp_fst_eq` prove $R(y, y^+) \ge 0$, $R(y_{\mathrm{s}}, y_{\mathrm{s}}) = 0$, and $R(y, y^+) = 0 \implies y = y_{\mathrm{s}}$ (which in turn yields full positive definiteness $M(y) = 0 \iff y = y_{\mathrm{s}}$ and $\mathcal{L}(y) = 0 \iff \forall j,\, y_j = y_{\mathrm{s}}$).

### 3. Contractive Reference Control $u_\sigma$ at $(\sigma, \beta \sigma)$ vs. $(\sigma, \sigma)$ in Section 5.3 (`eq::rho`, Theorem 3 `thm::Lyapunov`, lines 1053–1106)

- **Source location**: Section 5.3, lines 1053–1067 (`eq::rho`), Theorem 3 (`thm::Lyapunov`, lines 1077–1084), and proof step (`eq::utilde`–`eq::Vbound`, lines 1099–1106) of `arXiv:2208.12554`.
- **Note**: Line 1053 defines $u_\sigma$ as the minimizer of $V(y, y^+)$ at $(y, y^+) = (\sigma, \sigma)$ rather than at the $\beta$-contractive transition $(\sigma, \beta \sigma)$. In the proof of Theorem 3 (lines 1097–1105), the convex combination $\widetilde{u}_k = u_{\mathrm{s}} + \alpha \gamma^k (u_\sigma - u_{\mathrm{s}})$ is claimed to be feasible for $V(\widetilde{y}_k, \widetilde{y}_{k+1})$ with $\widetilde{y}_k = y_{\mathrm{s}} + \alpha \gamma^k (\sigma - y_{\mathrm{s}})$. If $u_\sigma$ is only feasible at $(\sigma, \sigma)$, convex combination with $(y_{\mathrm{s}}, y_{\mathrm{s}}, u_{\mathrm{s}})$ only maps $\widetilde{y}_k$ into $\widetilde{y}_k$, not into the contracted tube $\widetilde{y}_{k+1}$; when contracting $\sigma$ requires a much larger control effort than keeping $\sigma$ invariant, the resulting slope $\rho$ underestimates the true cost of contraction and $M$ fails the Lyapunov descent inequality at $y = \sigma$.
- **Lean counterexample**: `Papers.arxiv_2208_12554.errata_lyapunov_descent_fails_at_sigma_sigma` in `Papers/arxiv_2208_12554/ErrataCounterexamples.lean` constructs a 1D system ($\overline{A}_1 = 1$, $\overline{B}_1 = \frac{1}{100}$, $C = 0$, $\mathbb{X} = [-1, 1]$, $\mathbb{U} = [-100, 100]$, $\mathbb{W} = \{0\}$, $\sigma = (1, 1)^\top$, $\beta = 1/2$, $y_{\mathrm{s}} = 0$, $u_{\mathrm{s}} = 0$, $\lambda = 0$, $\ell(y, u) = \sqrt{1 + \|y\|_2^2} + \sqrt{1 + \|u\|_2^2}$) satisfying Assumptions 1 and 2 where the unique minimizer of $V(\sigma, \sigma)$ is $u_\sigma^{\mathrm{bad}} = 0$, giving $\gamma = 1/2$, $\rho_{\mathrm{bad}} = 2$, and $M_{\mathrm{bad}}(\sigma) < \frac{24}{5} \le \inf_{y^+} \{R(\sigma, y^+) + M_{\mathrm{bad}}(y^+)\}$.
- **Formalized statement**: Selecting $u_\sigma \in \mathrm{feasibleControls}(\sigma, \beta \sigma)$ (whose existence under Assumption 1 is proved in `exists_contractive_control`), `aux_control_mem_feasibleControls`, `terminalCost_isLyapunov` (Theorem 3), and `cctmpc_stability` (Theorem 4) hold under standard Lean axioms.

### 4. Appendix A Rank-Inequality Note in Theorem 1 (`thm::regularTemplates`)

- **Source location**: Section 3.4, Theorem 1 (`thm::regularTemplates`) and Appendix A of `arXiv:2208.12554`.
- **Note**: The informal proof of Theorem 1 in Appendix A reverses an inequality direction when deducing $|J| = 0$.
- **Formalized statement**: `exists_strict_face_point` and `regularConfigDomain_iff_exists_entirelySimple` in `Papers/arxiv_2208_12554/ConfigurationDomains.lean` establish $J = \emptyset$ directly via surjectivity of $Y_{I \cup J}$, avoiding the informal dimension-inequality reversal.

## Source & Attribution

- **Title**: *Configuration-Constrained Tube MPC*
- **Author(s)**: Mario E. Villanueva, Matthias A. Müller, Boris Houska
- **Copyright**: Copyright © 2022 Mario E. Villanueva, Matthias A. Müller, Boris Houska (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.12554 (`arXiv:2208.12554v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical definitions, lemmas, propositions, theorems, corollaries, and analytical examples/remarks of `arXiv:2208.12554` in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `megatheorem` axioms or open-conjecture hypotheses.

- **Formalized in full**: Sections 2, 3 (including Figure 1 and Remark 2), 4, 5, Section 6.3 (Example 3 analytical comparison against FPTMPC and DAFMPC), and Appendices A and B.
- **Outside formalization scope**: The purely numerical simulation plots and empirical suboptimality comparisons in Section 6.1 (Example 1) and Section 6.2 (Example 2), and complexity prose remarks (`rem::PolyConf`, `rem::complexity`, `rem::complexityQP`).
- **Source statement notes**: Three minor statement/hypothesis discrepancies in `arXiv:2208.12554` (for Lemma 2, equation `(31)`, and Theorem 3) are documented with concrete counterexamples and amended statements in `## Formalization Notes` and `Papers/arxiv_2208_12554/ErrataCounterexamples.lean`.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 3.1–3.4: Template polyhedra, faces, configurations, Prop. 1 (`prop::nonempty`), Lem. 1 (`lem::cone`), Cor. 1 (`cor::nonempty`) | `Papers/arxiv_2208_12554/Polyhedra.lean` | `naturalDomain`, `nonneg_subset_naturalDomain`, `face`, `IsEntirelySimple`, `faceConfig`, `IsLocallyConfigStable`, `configDomain`, `IsRegularConfigDomain`, `configDomain_isPolyhedralCone`, `naturalDomain_isPolyhedralCone_and_nonempty_interior` |
| Sec. 3.4 & App. A–B: Thm. 1 (`thm::regularTemplates`), Cor. 2 (`cor::LocalStability`), Cor. 3 (`cor::Prevalent`) | `Papers/arxiv_2208_12554/ConfigurationDomains.lean` | `regularConfigDomain_iff_exists_entirelySimple`, `locallyConfigStable_iff_entirelySimple`, `entirelySimple_ae_naturalDomain`, `volume_not_entirelySimple_eq_zero`, `dense_entirelySimple_naturalDomain` |
| Sec. 3.5: Vertex configuration domains $\mathbb{Y}_{\mathcal{V}}$ & Thm. 2 (`thm::convhull`) | `Papers/arxiv_2208_12554/VertexConfig.lean` | `vertexIndexSet`, `vertexMatrix`, `vertexConfigMatrix`, `mem_vertexConfigDomain_iff_matrix_le`, `polyhedron_eq_convexHull_vertices` |
| Sec. 3.5: Rem. 2 (`rem::2D`, `eq::ysupport`) planar polygons | `Papers/arxiv_2208_12554/PlanarConfig.lean` | `planarTemplate`, `planarTemplate_ones_isEntirelySimple`, `planarVertexConfigMatrix`, `planarVertexConfigDomain_eq_matrix_le`, `planar_exists_vertexConfig_eq` |
| Sec. 2 & Sec. 4: Uncertain linear systems, RCI/RFIT (`def::rci`, `def::rfit`), Cor. 4 (`cor::F`), Rem. 4 (`rem::ControlLaws`), Ass. 1 (`ass::contractive`), Rem. 5 (`rem::Y`), Lem. 2 (`lem::gamma`) | `Papers/arxiv_2208_12554/PolytopicTubes.lean` | `matrixPolytope`, `closedLoopProp`, `IsRCI`, `IsRFITFin`, `IsRFITInf`, `setPropagationMap`, `isRCI_iff_dynamics_isRobustControlInvariantSet`, `feasibleTubeTransitionSet`, `mem_setPropagationMap_iff_mem_feasibleTubeTransitionSet`, `simplex_affine_interpolation`, `IsContractiveTemplate`, `exists_contractive_iff_feasibility`, `contractionRate`, `contractionRate_mem_and_lt_one`, `exists_exponentially_convergent_tube` |
| Sec. 5.1–5.3: Ex. 1 (`ex::eq::ell`), cost-to-travel $V$, Ass. 2 (`ass::regular`), rotated cost $R$, terminal cost $M$, Thm. 3 (`thm::Lyapunov`) | `Papers/arxiv_2208_12554/TerminalLyapunov.lean` | `quadraticStageCost`, `strictConvexOn_quadraticStageCost`, `feasibleControls`, `costToTravel`, `IsRegularSteadyState`, `rotatedCost`, `rotatedCost_eq_zero_imp_fst_eq`, `terminalSlope`, `terminalCost`, `terminalCost_convex`, `terminalCost_isLyapunov` |
| Sec. 5.4: CCTMPC optimization (`eq::qp`), rotated tube Lyapunov function $\mathcal{L}$ (`eq::tocpR`), minimizer existence & uniqueness | `Papers/arxiv_2208_12554/TubeMPCProblem.lean` | `IsFeasibleCCTMPC`, `cctmpcObjective`, `lyapunovTube`, `IsCCTMPCMinimizer`, `cctmpcObjective_eq_rotated_add_const`, `lyapunovTube_eq_zero_iff`, `exists_cctmpcMinimizer`, `isCCTMPCMinimizer_unique` |
| Sec. 5.5: MPC feedback law $\mu_{\mathrm{MPC}}$ & Thm. 4 (`thm::stability`) | `Papers/arxiv_2208_12554/TubeMPCStability.lean` | `IsMPCFeedback`, `exists_mpcFeedback`, `mpcFeedback_mem_inputSet`, `mpcFeedback_nextState_mem_polyhedron`, `shifted_joint_feasible_and_descent`, `exists_parametric_cctmpc_policy`, `cctmpc_stability` |
| Sec. 3.3 Fig. 1 (`fig::configuration`) & Sec. 6.3 Ex. 3 (`sec::ex3`) | `Papers/arxiv_2208_12554/Examples.lean` | `fig1_shared_facets`, `fig1_faceConfig_ne`, `fig1_not_entirelySimple`, `fig1_prime_entirelySimple`, `ex3_optPolytope_isRCI`, `ex3_fptmpc_infeasible`, `ex3_dafmpc_not_affine`, `ex3_dafmpc_no_affineMap` |
| Source discrepancy counterexamples | `Papers/arxiv_2208_12554/ErrataCounterexamples.lean` | `errata_lemma_gamma_infeasible_without_pos_sigma`, `errata_lemma_gamma_ge_one_at_zero_sigma`, `errata_rotatedCost_zero_off_diagonal`, `errata_lyapunov_descent_fails_at_sigma_sigma` |
| Intended-domain Thm. 3 / Thm. 4 joint witnesses (`sqrtStageCost` & Ex. 1 `quadraticStageCost`) | `Papers/arxiv_2208_12554/JointWitnesses.lean` | `witness_terminalCost_isLyapunov`, `witness_cctmpc_stability`, `quadWitness_terminalCost_isLyapunov`, `quadWitness_cctmpc_stability` |
