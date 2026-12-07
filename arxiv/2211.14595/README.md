# Tube-based Distributionally Robust Model Predictive Control for Nonlinear Process Systems via Linearization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the mathematical definitions, linearization reductions, exact Wasserstein distributionally robust conic/LP reformulations, tightened constraint analysis, online sample-accumulation algorithm, nonlinear case-study models, and offset-free tracking extension from `arXiv:2211.14595v1`.

## Formalization Notes

All references below are to the compiled text of `arXiv:2211.14595v1` (Zhengang Zhong, Ehecatl Antonio del Rio-Chanona, and Panagiotis Petsagkourakis, *"Tube-based Distributionally Robust Model Predictive Control for Nonlinear Process Systems via Linearization"*). Each discrepancy is accompanied by a compiling Lean 4 counterexample on genuine carriers in `Papers/arxiv_2211_14595/Errata.lean` (inside `namespace Papers.arxiv_2211_14595`) and its amended statement in the main formalization modules.

### 1. Missing $1/p$ Exponent in the Wasserstein Metric Display (Definition 1, Eq. (6))

- **Source statement**: Definition 1 (Eq. (6)) writes the order-$p$ Wasserstein distance ($p \ge 1$) without the outer $1/p$ power:
  $$d_{w}(\mathbb{Q}_{1}, \mathbb{Q}_{2}) := \inf_{\Pi} \int_{\mathbb{W}_{\xi}^{2}} \|\xi_{1} - \xi_{2}\|^{p}\,\Pi(\mathrm{d}\xi_{1}, \mathrm{d}\xi_{2})$$
  (note that line 212 of `main.tex` retains the $(\cdot)^{1/p}$ formula in a commented-out line).
- **Discrepancy and counterexample**: Without the outer $1/p$ exponent, $d_w$ does not satisfy the triangle inequality for $p > 1$ and is therefore not a metric (nor does dual Lipschitz norm regularization match the $1$-Wasserstein Kantorovich–Rubinstein duality used in Section 4.2 unless $p = 1$ or the $1/p$ exponent is restored). For $p = 2$ on $\mathbb{R}$ and Dirac measures $\delta_0, \delta_1, \delta_2$, omitting the $1/p$ root yields $d_w(\delta_0, \delta_1) = 1$, $d_w(\delta_1, \delta_2) = 1$, and $d_w(\delta_0, \delta_2) = 4 > 1 + 1$.
- **Lean verification**: `unrootedWassersteinCost`, `unrootedWassersteinCost_dirac`, and `erratum_wasserstein_missing_inv_p_triangle` in `Papers/arxiv_2211_14595/Errata.lean`.
- **Formalized statement**: Restore the $1/p$ exponent $\left(\inf_{\Pi} \int \|\xi_1 - \xi_2\|^p\,\Pi(\mathrm{d}\xi_1, \mathrm{d}\xi_2)\right)^{1/p}$ (specialized to $p = 1$ in `wassersteinAmbiguitySet` via `Optimization.transportAmbiguityBall` / `ChanceConstrained.wassersteinAmbiguityBall 1`).

### 2. Duplicate $+\delta_k$ Term in Approximated State Expressions (Eq. (8); Appendix A, Eq. (A.3))

- **Source statement**: In Eq. (8), the nominal state dynamics are defined by
  $$z_{i+1 \mid k} = A_k z_{i \mid k} + B_k v_{i \mid k} + \delta_k, \qquad z_{0 \mid k} = x_k,$$
  so the predicted state at step $i$ is $x_{i \mid k} = z_{i \mid k} + e_{i \mid k}$ (as used in Theorem 1's proof). However, the stage cost and distributionally robust state constraints in Eq. (8), as well as Appendix A's offset-free tracking problem (Eq. (A.3)), write $z_{i \mid k} + e_{i \mid k} + \delta_k$ with a second $+\delta_k$ term (while the terminal cost in Eq. (8) writes $z_{N \mid k} + e_{N \mid k}$ without $+\delta_k$).
- **Discrepancy and counterexample**: Whenever the linearization error $\delta_k = f(x_k, u_{k-1}) - A_k x_k - B_k u_{k-1}$ is nonzero, adding $+\delta_k$ again shifts both the expected quadratic objective (by trajectory-dependent cross terms $2\delta_k^\top Q z_{i \mid k}$) and the state constraint evaluation by $[F]_j \delta_k$, making Eq. (8) inequivalent to Theorem 1's reformulation (Eq. (19)). For the 1D nonlinear plant $f(x, u) = x^2$ linearized at $(x_k, u_{k-1}) = (1, 0)$ (where $A_k = 2$, $B_k = 0$, $\delta_k = -1 \neq 0$, $z_0 = 1$, $z_1 = 1$), with zero disturbance, $\varepsilon = 0$, and state constraint $x_1 \le 1/2$, the unmodified constraint evaluates to $1 + 0 - 1 = 0 \le 1/2$ (feasible), whereas both the repaired stochastic problem and Theorem 1's conic program evaluate to $1 > 1/2$ (infeasible).
- **Lean verification**: `IsUnrepairedApproxStateConstraint` and `erratum_approxProb_duplicate_delta` in `Papers/arxiv_2211_14595/Errata.lean`.
- **Formalized statement**: Use $z_{i \mid k} + e_{i \mid k}$ consistently across stage costs and state constraints (`tubeApproxExpectedObj`, `IsApproxTubeDrmpcFeasible`, `offsetFreeExpectedObj`, and `IsOffsetFreeTubeDrmpcFeasible`).

### 3. Stage-Sum Index Range and Terminal Weight in the Conic Objective Displays (Theorem 1, Eq. (19); Section 4.3, Eq. (26); Appendix A, Eq. (A.4))

- **Source statement**: In Eq. (8) and Eq. (A.3), the expected quadratic objective sums stage costs over $i \in \{0, \dots, N-1\}$ and weights the terminal state by $Q_f$. In Eq. (19), Theorem 1's proof, Eq. (26), and Eq. (A.4), the deterministic objective is instead printed as
  $$\sum_{i=1}^{N-1} z_{i \mid k}^{\top} Q z_{i \mid k} + v_{i \mid k}^{\top} R v_{i \mid k} + z_{N \mid k}^{\top} Q z_{N \mid k},$$
  starting the sum at $i = 1$ and writing $Q$ instead of $Q_f$ at step $N$.
- **Discrepancy and counterexample**: Because $e_{0 \mid k} = 0$ almost surely and $\mathbb{E}[e_{i \mid k}] = 0$ under Assumption 3, expanding the expectation of the true stage cost produces $\sum_{i=0}^{N-1} (z_{i \mid k}^\top Q z_{i \mid k} + v_{i \mid k}^\top R v_{i \mid k}) + z_{N \mid k}^\top Q_f z_{N \mid k} + c$, where only the error-covariance term $c$ is independent of $(\mathbf{z}, \mathbf{v})$. Omitting the $i = 0$ term drops the decision variable penalty $v_{0 \mid k}^\top R v_{0 \mid k}$ (leaving the first control move unpenalized in the objective), and replacing $Q_f$ by $Q$ alters the terminal weight when $Q_f \neq Q$. On a 1D $N = 2$ system with positive-definite weights $Q = [[1]]$, $R = [[1]]$, and $Q_f = [[2]]$, two trajectories $(z_1, v_1)$ and $(z_2, v_2)$ satisfy `tubeConicDetObj 2 Q R Qf z₂ v₂ = 5 < 8 = tubeConicDetObj 2 Q R Qf z₁ v₁` under the true objective, whereas the printed formula reverses the strict preference (`printedConicObj 2 Q R z₁ v₁ = 2 < 3 = printedConicObj 2 Q R z₂ v₂`).
- **Lean verification**: `printedConicObj` and `erratum_seqLinMpc_objective_mismatch` in `Papers/arxiv_2211_14595/Errata.lean`.
- **Formalized statement**: Include the $i = 0$ term $z_{0 \mid k}^\top Q z_{0 \mid k} + v_{0 \mid k}^\top R v_{0 \mid k}$ and terminal weight $Q_f$ (`tubeConicDetObj`, proved exact up to `tubeErrorVarianceConst` in `tubeApproxExpectedObj_eq_det_add_const` and `offsetFreeExpectedObj_eq_det_add_const`).

### 4. Dual Variable Indexing in the Tightened Conic Reformulation and Matrix Block Dimensions (Theorem 1; Section 4.3, Eqs. (25) and (26))

- **Source statement**: In Section 4.3, Eq. (25) imposes the distributionally robust expectation of the pointwise maximum state constraint violation:
  $$\max_{\mathbb{P}_k \in \mathcal{P}_k} \mathbb{E}_{\mathbb{P}_k}\left\{ \max_{j \in \mathbb{N}_1^{(N-1) n_F + n_{F_N}}} I_j^\top (\tilde{F} x_{[1,N] \mid k} - \tilde{f}) \right\} \le 0.$$
  In the dual reformulation Eq. (26), the dual variables $(\lambda_j, s_{jl})$ are indexed per stacked row $j$:
  $$\lambda_j \varepsilon + \frac{1}{N_k} \sum_{l=1}^{N_k} s_{jl} \le 0, \qquad \|H_\xi^\top \gamma_{jl} - I_j^\top (\tilde{F} D_x)\|_\infty \le \lambda_j.$$
  Additionally, in Section 4.3, $\tilde{F}$ and $\tilde{f}$ are written as row concatenations $[F \;\dotsb\; F \; F_N]^\top$ and $[f \;\dotsb\; f \; f_N]^\top$ (and multiplied into $\mathbf{z} + D_x \hat{\xi}^{(l)}$ in Eq. (26) despite $D_x$ in Theorem 1 having $N + 1$ block rows for steps $0, \dots, N$ whereas $x_{[1,N]\mid k}$ stacks steps $1, \dots, N$), and in Theorem 1 the lower-right entry of the $N$-column block matrix $D_u$ displays an extra trailing $0$ block.
- **Discrepancy and counterexample**: By Wasserstein duality for finite-supremum integrands (Mohajerin Esfahani & Kuhn, 2018), exchanging $\sup_{\mathbb{P}_k \in \mathcal{P}_k}$ and the inner $\max_j$ is strictly weaker than Eq. (25): indexing $(\lambda_j, s_{jl})$ separately by row $j$ dualizes $\max_j \sup_{\mathbb{P}_k \in \mathcal{P}_k} \mathbb{E}_{\mathbb{P}_k}\{I_j^\top (\tilde{F} x_{[1,N]\mid k} - \tilde{f})\} \le 0$, which collapses back to the per-constraint formulation Eq. (19) rather than the more conservative tightened formulation Eq. (25). On a concrete 1D system with $N = 1$, $n_F = 0$, $n_{F_N} = 2$, $N_k = 2$, and $\varepsilon = 1/2$, the row-indexed dual system (`IsUnrepairedTightenedDualFeasible`) is satisfiable because each constraint row $j \in \{0, 1\}$ can choose a different epigraph vector $s_{jl}$, whereas Eq. (25) (`IsTightenedTubeDrmpcFeasible`) and its exact dual (`IsTightenedConicDrmpcFeasible`) are infeasible.
- **Lean verification**: `IsUnrepairedTightenedDualFeasible` and `erratum_stackedF_and_du_blocks` in `Papers/arxiv_2211_14595/Errata.lean`, paired with `tightened_conic_reformulation_feasible_iff` and `tightened_strict_gap_witness` in `Papers/arxiv_2211_14595/TightenedConstraints.lean`.
- **Formalized statement**: Use a single shared scalar dual variable $\lambda \ge 0$ and per-sample epigraph variables $s_l$ ($l \in \mathbb{N}_1^{N_k}$) across all stacked rows $j$ (with $\lambda \varepsilon + \frac{1}{N_k} \sum_{l=1}^{N_k} s_l \le 0$), together with block-diagonal stacking $\tilde{F} = \operatorname{diag}(F, \dots, F, F_N)$ acting on predicted states $x_{[1,N]\mid k}$ (`stackedHorizonStateMatrix`, `stackedHorizonStateRhs`, `tightenedStateDualVec`, and `disturbanceControlConvBlock`).

## Source & Attribution

- **Title**: *Tube-based Distributionally Robust Model Predictive Control for Nonlinear Process Systems via Linearization*
- **Author(s)**: Zhengang Zhong, Ehecatl Antonio del Rio-Chanona, and Panagiotis Petsagkourakis
- **Copyright**: Copyright © 2022 Zhengang Zhong, Ehecatl Antonio del Rio-Chanona, and Panagiotis Petsagkourakis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.14595 (`arXiv:2211.14595v1`); arXiv eess.SY (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axioms**: Every theorem, lemma, and counterexample in `Papers.arxiv_2211_14595` is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`s.
- **Mathematical scope**: All compiled definitions, assumptions, linearization theorems (successive linearization and SISO full relative-degree Brunovsky normal-form feedback linearization), Theorem 1, Section 4.3 tightened-state reformulation and Jensen conservativeness gap, Section 4.4 online sample-accumulation algorithm (`Algorithm 1`), Wasserstein ambiguity-radius monotonicity laws, Section 5.1 nonlinear mass-spring and Section 5.2 cyclopentenol CSTR analytical models (with joint intended-domain non-vacuity witnesses), and Appendix A offset-free tracking reformulation are formalized in full. Empirical closed-loop simulation plots in Section 6 (Figures 1–4 and Table 1) are not re-executed numerically, while the analytical monotonicity laws and models underlying those experiments are formally proved.
- **Source statement discrepancies**: Four discrepancies in `arXiv:2211.14595v1` (the missing $1/p$ exponent in Definition 1's Wasserstein metric display, the duplicate $+\delta_k$ term in the approximated stochastic constraints, the $i = 1$ stage-sum index and terminal $Q$ weight in the conic objective display, and the row-indexed dual variables $(\lambda_j, s_{jl})$ in the tightened reformulation display) are amended in the main theorems and accompanied by compiling counterexamples in `Papers.arxiv_2211_14595.Errata` and `## Formalization Notes`.

## Module & Source Correspondence

| Module (`Papers/arxiv_2211_14595/`) | Compiled Source Section (`main.tex`) | Key Declarations |
|:--- |:--- |:--- |
| `Defs.lean` | Sections 2–4.1: Problem 1 (Eq. (5)), Assumption 1, Definition 1 (Eqs. (6)–(7)), Eq. (8) | `nonlinearPlantRollout`, `disturbanceSupport`, `horizonDisturbanceSupport`, `wassersteinAmbiguitySet`, `IsNonlinearDrmpcFeasible`, `IsApproxTubeDrmpcFeasible` |
| `Linearization.lean` | Section 4.1.1, Section 4.1.2 (Assumption 2, Eq. (13), Remark 1) | `succLinStateMatrix`, `succLinError_isLittleO`, `siso_fullRelativeDegree_brunovsky_normalForm`, `massSpring_feedbackLinearization_witness`, `inner_polytopic_input_approx_sound` |
| `Reformulation.lean` | Section 4.2: Assumption 3, Theorem 1 (Eqs. (19), (21), (24)) | `IsZeroMeanFiniteVarDisturbance`, `tubeApproxExpectedObj_eq_det_add_const`, `exact_reformulation_feasible_iff`, `exact_reformulation_optimal_iff` |
| `TightenedConstraints.lean` | Section 4.3: Tightenings (Eqs. (25) and (26)) | `IsTightenedTubeDrmpcFeasible`, `IsTightenedConicDrmpcFeasible`, `tightened_conic_reformulation_feasible_iff`, `tightened_implies_approxTube`, `tightened_strict_gap_witness` |
| `Algorithm.lean` | Section 4.4 (Algorithm 1), Section 3 / Section 6 radius monotonicity, Sections 5.1 & 5.2 case studies | `DrmpcOnlineState`, `drmpcOnlineRun_mem_horizonDisturbanceSupport`, `conicTubeDrmpcOptVal_mono_radius`, `massSpring_joint_nonvacuity`, `cstrStandardParams_operatingPoint_props` |
| `OffsetFree.lean` | Appendix A (augmented system dynamics, Eqs. (A.3) and (A.4)) | `augSystemStep`, `cstrObserverStep_fixed_of_zero_innov`, `offsetFree_aux_dynamics_iff`, `offsetFree_conic_reformulation_optimal_iff`, `cstr_offsetFree_joint_nonvacuity` |
| `Errata.lean` | Counterexamples for `arXiv:2211.14595v1` statement discrepancies | `erratum_wasserstein_missing_inv_p_triangle`, `erratum_approxProb_duplicate_delta`, `erratum_seqLinMpc_objective_mismatch`, `erratum_stackedF_and_du_blocks` |
| `../arxiv_2211_14595.lean` | Root re-export module | Re-exports all seven submodules |
