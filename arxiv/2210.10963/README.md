# UAV-Assisted Multi-Cluster Over-the-Air Computation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2210.10963v1` (*UAV-Assisted Multi-Cluster Over-the-Air
Computation* by Min Fu, Yong Zhou, Yuanming Shi, Chunxiao Jiang, and Wei Zhang) from the compiled
source `multiUAV_draft.tex`.

## Source & Attribution

- **Title**: *UAV-Assisted Multi-Cluster Over-the-Air Computation*
- **Author(s)**: Min Fu, Yong Zhou, Yuanming Shi, Chunxiao Jiang, Wei Zhang
- **Copyright**: Copyright © 2022 Min Fu, Yong Zhou, Yuanming Shi, Chunxiao Jiang, Wei Zhang
  (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.10963 (`arXiv:2210.10963v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Covered mathematical scope (Sections II–IV)**: LoS UAV-to-device channel model and instantaneous
  MSE decomposition; stochastic expected MSE derivation over independent zero-mean unit-variance
  data and complex AWGN (with a non-vacuous proper complex Gaussian witness); phase-alignment
  optimality; problems $\mathscr{P}$, $\mathscr{P}_1(D)$, and $\mathscr{P}_2$ with monotonicity
  (Proposition 1), task pruning (Remark 2), task-count upper bound, and zero-power triviality
  threshold; scheduling Lagrangian duality (Lemma 1, Theorem 1 via `Tuple.sort`, dual
  supergradients); transmit-power QCQP convexity and Remark 3; normalizing-factor closed-form
  optimality (Proposition 2) and Remark 4 tradeoff monotonicity; trajectory SCA convexity, Taylor
  minorants, conservative feasibility, and optimal-value upper bound; 4-block BCD-SCA monotone
  convergence (Algorithm 2); repaired integer bisection (Algorithm 3); initialization feasibility and
  circular periodicity; and orthogonal TDMA transmission (Section IV.B).
- **Outside formal scope**: Numerical simulation figures (Figures 2–9) and asymptotic big-O
  iteration complexity remarks in Section III.E are empirical/computational experiments rather than
  proved theorems.
- **Discrepancies and repairs**: Ten verified formula, sign, scaling, and algorithmic
  discrepancies in `arXiv:2210.10963v1` are repaired in the main modules and disproved with
  compiling counterexamples on concrete valid `AirCompNetwork` instances in
  [Formalization Notes](#formalization-notes) and
  [`ErrataCounterexamples.lean`](Papers/arxiv_2210_10963/ErrataCounterexamples.lean).

## Module Map

| Module | Source Coverage | Key Declarations |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2210_10963/Defs.lean) | Section II.A–B (`Eq:channel`–`Eq:instant MSE`, Remark 1) | `AirCompNetwork`, `channelCoeff`, `IsBinarySchedule`, `WithinPowerBudget`, `IsFeasibleTrajectory`, `complexSlotMse`, `alignedSlotMse`, `clusterSlotMse_eq_components` |
| [`StochasticMSE.lean`](Papers/arxiv_2210_10963/StochasticMSE.lean) | Section II.A–B (`Eq: desired function`–`Neq:instantaneous MSE`) | `targetAverage`, `receivedSignal`, `estimatedAverage`, `expected_mse_eq_complexSlotMse_of_indep`, `complexSlotMse_ge_alignedSlotMse`, `phaseAlignedPrecoder`, `exists_properComplexGaussian_stochasticModel` |
| [`ProblemReformulation.lean`](Papers/arxiv_2210_10963/ProblemReformulation.lean) | Sections II.C–D, IV.A (`Problem:original`, Prop. 1, Remark 2, `Eq:upper Bound`) | `IsFeasibleP`, `IsFeasibleP1`, `gammaOptWithTop`, `gammaOptWithTop_mono`, `feasibleP_and_minTasks_iff_feasibleP1_one`, `exists_optimalP1_eq_taskCount`, `minTasks_le_div_clusters`, `trivial_zero_power_feasible_iff`, `sample_active_feasibleP` |
| [`SchedulingDuality.lean`](Papers/arxiv_2210_10963/SchedulingDuality.lean) | Section III.A (`Subproblem:A original`–`Algo:A solution`, Lemma 1, Thm. 1) | `IsFeasibleSubA`, `partialLagrangian`, `dualFunA`, `bddBelow_partialLagrangian_iff_sum_lambda_eq_one`, `dualFunA_le_sInf_subARelaxed`, `optClusterAssoc`, `optClusterAssoc_achieves_dualFunA`, `partialLagrangian_supergradient_ineq` |
| [`PowerAndNormFactor.lean`](Papers/arxiv_2210_10963/PowerAndNormFactor.lean) | Sections III.B–C (`Subproblem:P solved`–`eta remark`, Prop. 2, Remarks 3–4) | `IsFeasibleSubP`, `convexOn_powerMseLHS`, `convex_feasibleSubP`, `feasibleSubP_zeroUnscheduled`, `optNormFactor_isOptimal_subEta`, `optNormFactor_antitone_interference`, `misalignmentQuad_antitoneOn` |
| [`TrajectorySCA.lean`](Papers/arxiv_2210_10963/TrajectorySCA.lean) | Section III.D (`Subproblem:Q original`–`Subproblem:Q solved`) | `IsFeasibleSubQ`, `gHatTerm`, `IsFeasibleSubQReduced`, `isFeasibleSubQ_iff_exists_reduced`, `fTermLowerBound`, `convexOn_gHatTerm`, `fTerm_ge_fTermLowerBound`, `convexOn_scaSurrogate`, `convex_feasibleSubQSCA`, `feasibleSubQSCA_to_feasibleSubQ`, `sInf_subQ_le_sInf_subQSCA` |
| [`OverallAlgorithm.lean`](Papers/arxiv_2210_10963/OverallAlgorithm.lean) | Sections III.E, IV.B (`Algo:BCD-SCA`, `Algo:main`, TDMA) | `BCDIterate`, `IsBcdScaSweep`, `bcdScaSeq_converges`, `canonicalBcdScaSeq_converges`, `repairedBisectionStep`, `repairedBisectionIter_p2_optimal`, `withinPowerBudget_initEqualPower_iff`, `circularTrajectory_periodic`, `IsOrthogonalSchedule` |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2210_10963/ErrataCounterexamples.lean) | Compiled source discrepancies | `SatisfiesPaperAssumptions`, `erratum1_complexSlotMse_vs_literal` through `erratum10_fTerm_factored_sum_false` |

## Verification

- Build: `lake build`
- Lint & axiom audit: `lake exe runLinter --no-build`
- Module system: `lake env .lake/build/bin/module-system 'Papers.arxiv_2210_10963'`

## Formalization Notes

Compiled source checked:
`multiUAV_draft.tex` (`arXiv:2210.10963v1`).

Every item below documents a discrepancy in the compiled source that fails under the paper's
standing assumptions ($M \le L$, $0 < \varepsilon_l < 1$, $\gamma \ge 2$, $H, \beta_0, \sigma^2, T > 0$,
and $P_k, V_{\max}, d_{\min} \ge 0$), together with the repaired Lean statement and a compiling
counterexample in [`ErrataCounterexamples.lean`](Papers/arxiv_2210_10963/ErrataCounterexamples.lean).

### 1. Missing Modulus Bars in `\eqref{Eq:instant MSE-m}` (`multiUAV_draft.tex:289`)

- **Source statement**: Writes $(\eta_{l,m}[n] b_k[n] h_{k,m}[n] - 1)^2 + \eta_{l,m}^2[n](\hat{I}_{l,m}[n] + \sigma^2)$ without modulus bars despite $b_k[n] \in \mathbb{C}$ and $\eta_{l,m}[n] \in \mathbb{C}$ (`multiUAV_draft.tex:264, 274`).
- **Counterexample**: On `singleUnitNet` ($K_0 = 1, \sigma^2 = 1, \varepsilon_0 = 1/2$), setting $\eta = i$ and $b = 0$ gives true MSE `complexSlotMse = 2`, whereas the un-barred expression `literalComplexSlotMse` evaluates to `((-1)^2 + i^2 (0 + 1)) / 1 = 0` (`erratum1_complexSlotMse_vs_literal`).
- **Repair**: `complexSlotMse` (`Defs.lean`) and `expected_mse_eq_complexSlotMse_of_indep` (`StochasticMSE.lean`) use squared moduli `‖·‖ ^ 2`.

### 2. Task-Count Equality Claim for Optimal Solutions of $\mathscr{P}_1$ (`Remark \ref{Remark:original problem}`, `multiUAV_draft.tex:411-414`)

- **Source statement**: States that equality holds in all constraints $\sum_{n,m} a_{l,m}[n] \ge D$ for the optimal solution of $\mathscr{P}_1(D)$.
- **Counterexample**: On `twoSlotZeroPowerNet` ($M = 1, L = 1, N = 2, K_0 = 2, P_k = 0, \varepsilon_0 = 3/4$) at $D = 1$, every feasible schedule has $\Gamma \ge 2/3$, and both `a₂ ≡ 1` (with task count $2 \neq 1$) and `a₁ = (1, 0)` (with task count $1$) satisfy `IsOptimalP1` at $\Gamma^\star = 2/3$ (`erratum2_remark2_equality_false`).
- **Repair**: `exists_optimalP1_eq_taskCount` (`ProblemReformulation.lean`) proves that *there exists* a pruned schedule $a'$ achieving the same optimal $\Gamma^\star$ with exact equality $\sum_{n,m} a'_{l,m}[n] = D$.

### 3. Omission of $\bm{\lambda} \succeq 0$ in `\eqref{Subproblem:A dual problem}` (`multiUAV_draft.tex:481`)

- **Source statement**: Constrains $\sum_{l,n} \lambda_{l,n} = 1$, $\bm{\beta} \succeq 0$, $\bm{\nu} \succeq 0$ without $\bm{\lambda} \succeq 0$, yet invokes Theorem 1 (`\ref{theorem:A-solution}`) to minimize `\eqref{Subproblem:A dual function-A}` by setting the $D$ smallest $x_{l,m}[n]$ entries to $1$ and the rest to $0$.
- **Counterexample**: On `threeSlotNet` ($M = 1, L = 1, N = 3, D = 1$) with `mseRatios ≡ 1`, $\lambda = (2, -1/2, -1/2)$, $\beta = 0$, $\nu = 0$ satisfies $\sum \lambda = 1$ and $\beta, \nu \ge 0$. Any $D = 1$ top-selector `optClusterAssoc` gives objective $\ge -1/2$, whereas the feasible relaxed vector $a_{\mathrm{alt}} = (0, 1, 1) \in \mathrm{dualDomA}$ (which sets two negative entries to $1$) achieves $-1 < -1/2$ (`erratum3_missing_lambda_nonneg_breaks_thm1`).
- **Repair**: Dual weak duality (`dualFunA_le_sInf_subARelaxed`) and Theorem 1 (`optClusterAssoc_minimizes_clusterCost`, `optClusterAssoc_achieves_dualFunA` in `SchedulingDuality.lean`) explicitly assume `0 ≤ lam` / `0 ≤ x`.

### 4. LP Integrality Gap and Dual Primal Recovery Failure (`multiUAV_draft.tex:451, 548-555`)

- **Source statement**: Claims that solving the dual of the LP relaxation and applying `\eqref{Eq:A-solution}` uniquely determines an optimal binary solution to `\eqref{Subproblem:A original}`.
- **Counterexamples**: On `twoClusterNet` ($L = 2, M = 1, N = 2, D = 1$) with `mseRatios ≡ 1`:
  1. Every binary feasible schedule has $\Gamma \ge 1$, whereas the relaxed schedule $a_{\mathrm{rel}} \equiv 1/2$ is feasible at $\Gamma = 1/2 < 1$ (`erratum4_integrality_gap`).
  2. At the optimal dual point $\lambda^\star \equiv 1/4, \beta^\star \equiv 0, \nu^\star \equiv 1/4$ (achieving zero relaxation gap `dualFunA = 1/2`), `dualAssocCost` is constant $1/2$, so cluster-wise sorting `optClusterAssoc` assigns both clusters to the same slot and violates `\eqref{Cons:A cluster}` (`¬ IsBinarySchedule`, `erratum4_dual_primal_recovery_failure`).
- **Repair**: `SchedulingDuality.lean` proves exact weak duality for the LP relaxation (`dualFunA_le_sInf_subARelaxed`) and cluster-level optimality (`optClusterAssoc_achieves_dualFunA`) without claiming zero integrality gap or binary recovery from dual variables alone.

### 5. Subgradient `\eqref{Eq:lambda}` and `1/(KN)` Initialization (`multiUAV_draft.tex:430, 542`)

- **Source statement**: Line 542 writes $\sum_m a_{l,m}[n](\mathrm{mse}_{l,m,n}/\varepsilon_l - \Gamma)$ (multiplying $\Gamma$ by $\sum_m a_{l,m}[n]$) with an unmatched parenthesis, and Algorithm 1 step 2 (`multiUAV_draft.tex:430`) initializes $\lambda_{l,n} = 1/(KN)$.
- **Counterexamples**: When $a_{l,m}[n] = 0$ for all $m$ and $\Gamma = 1$, the true partial derivative of the Lagrangian wrt $\lambda_{l,n}$ is `dualSubgradientLambda = -1`, whereas `literalSubgradientLambda = 0` (`erratum5_subgradient_lambda_vs_literal`). On `twoDeviceSingleSlotNet` ($K = 2, L = 1, N = 1$), $\sum_{l,n} 1/(KN) = 1/2 \neq 1$, violating Lemma 1 and making `partialLagrangian` unbounded below (`erratum5_init_lambda_unbounded`).
- **Repair**: `dualSubgradientLambda` uses `(∑ m, a l m n * mseRatios l m n) - Γ`, and `initDualLambda` uses `1 / (L * N)` (`sum_initDualLambda_eq_one`, `SchedulingDuality.lean`).

### 6. Missing Sum and Scaling in `\eqref{Cons:target MSE-eta}` and Missing `1/ε_l` in `\eqref{Solution:eta-Gamma}` (`multiUAV_draft.tex:605, 630`)

- **Source statement**: `\eqref{Cons:target MSE-eta}` drops $\sum_{k \in \mathcal{K}_l}$ and outer brackets while keeping $K_l^2$ on the RHS, and `\eqref{Solution:eta-Gamma}` sets $\Gamma^\star = \max_{l,n} \mathrm{MSE}_{l,n}$ without dividing by $\varepsilon_l$.
- **Counterexamples**:
  1. On `twoDeviceSingleSlotNet` ($K_0 = 2, \varepsilon_0 = 1/4$) at $(a = 1, p = 0, \eta = 0, \Gamma = 1)$, `literalEtaConstraint` holds ($1/4 \le 1$) even though `clusterSlotMse = 1/2 > 1/4` (`erratum6_eta_constraint_vs_literal`).
  2. On `singleUnitNet` ($K_0 = 1, \varepsilon_0 = 1/2$) at $(a = 1, p = 0)$, `literalOptGammaEta = 1` violates $\mathrm{MSE}_{0,0} \le \Gamma \varepsilon_0$ ($1 > 1/2$), whereas `optGammaOfNormFactor = 2` is feasible and optimal (`erratum6_eta_gamma_unscaled`).
- **Repair**: `IsFeasibleSubEta` and `optGammaOfNormFactor` divide `clusterSlotMse` by `P.mseThreshold l` (`optNormFactor_isOptimal_subEta`, `PowerAndNormFactor.lean`).

### 7. Scaling Discrepancies in $C_{l,m}[n]$, `\eqref{Eq:instant MSE_Q}`, `\eqref{Cons:target MSE-QS}`, and `\eqref{Cons:target MSE SCA}` (`multiUAV_draft.tex:661, 668, 687, 749`)

- **Source statement**: `C_{l,m}[n]` writes $K$ instead of $K_l$ (`multiUAV_draft.tex:661`); `\eqref{Eq:instant MSE_Q}` omits $1/K_l^2$ (`multiUAV_draft.tex:668`); and `\eqref{Cons:target MSE-QS}` and `\eqref{Cons:target MSE SCA}` drop $K_l^2$ on the RHS (`multiUAV_draft.tex:687, 749`).
- **Counterexamples**: On `subQScaleNet` ($K_0 = 2, \varepsilon_0 = 3/4$) at $(a = 1, p = 0, \eta = 0, \Gamma = 1)$, `(1, q)` is feasible for both `IsFeasibleSubQ` and `IsFeasibleSubQSCA`, yet `gHatTerm + cTerm - fTermLowerBound = 2 > 3/4 = ε_0 Γ` (`erratum7_subQ_missing_K_sq`). On `twoClusterNet` ($L = 2, K_l \equiv 1$), `K_0^2 * alignedSlotMse = 1`, whereas `gTerm + literalCTerm - fTerm = 2 ≠ 1` (`erratum7_cTerm_total_K`).
- **Repair**: `TrajectorySCA.lean` defines `cTerm` with `(P.clusterSize l : ℝ)` and scales the RHS of `\eqref{Cons:target MSE-QS}` and `\eqref{Cons:target MSE SCA}` by `(P.clusterSize l : ℝ) ^ 2`.

### 8. Unsquared $d_{\min}$ in `\eqref{Cons:Q collision SCA}` (`multiUAV_draft.tex:751`)

- **Source statement**: Writes $d^{\mathrm{lb}}_{m,i}[n] \ge d_{\min}$ even though $d^{\mathrm{lb}}_{m,i}[n]$ lower-bounds $\|\mathbf{q}_m[n] - \mathbf{q}_i[n]\|_2^2$ rather than $\|\mathbf{q}_m[n] - \mathbf{q}_i[n]\|_2$.
- **Counterexample**: On `twoUavCollisionNet` ($M = 2, L = 2, d_{\min} = 100$), placing the two UAVs $10\,\mathrm{m}$ apart satisfies $100 = d^{\mathrm{lb}}_{0,1}[0] \ge d_{\min} = 100$ while violating the collision constraint $10 < 100$ (`erratum8_collision_unsquared_dmin`).
- **Repair**: `IsFeasibleSubQSCA` (`TrajectorySCA.lean`) enforces `P.minSep ^ 2 ≤ collisionLowerBound ...`.

### 9. Algorithm 3 Bisection Termination at $D_{\max}$ and Power Initialization $P_k/D$ (`multiUAV_draft.tex:763-774, 794`)

- **Source statements**: Algorithm 3 initializes $(D_{\min}, D_{\max}) = (0, \lfloor TM/(\delta L) \rfloor)$, updates $D = \lceil (D_{\min} + D_{\max})/2 \rceil$, and stops when $D_{\max} - D_{\min} \le 1$; Section III.E initializes $p_k[n] = P_k / D$.
- **Counterexamples**:
  1. Whenever $u - l \ge 2$ and the midpoint passes, $\lceil (l + u)/2 \rceil < u$, so Algorithm 3 never tests $D_{\max} \ge 2$; on `twoSlotPosPowerNet` ($N = 2$), $D = 2$ is feasible (`gammaOpt ≤ 1`), yet one step from $(0, 2)$ moves to $(1, 2)$, meets $D_{\max} - D_{\min} \le 1$, and outputs $1 < 2$ (`erratum9_bisection_midpoint_lt_upper`, `erratum9_bisection_premature_stop`).
  2. Whenever $0 < D < N$ and $P_{l_0, k_0} > 0$, $\sum_{n=1}^N P_k / D = (N/D) P_k > P_k$, violating `\eqref{Cons:power}` (`erratum9_power_init_exceeds_budget_of_lt`, `erratum9_power_init_exceeds_budget` with $N = 2, D = 1$).
- **Repair**: `OverallAlgorithm.lean` initializes `repairedBisectionIter` on `(0, maxTaskUpperBound P + 1)` with floor midpoints `(l + u) / 2` (`repairedBisectionIter_p2_optimal`) and proves `uniformBudgetPower` (`P_k / N`) is always budget-feasible (`withinPowerBudget_uniformBudgetPower`).

### 10. Unbound Index and Factored Sum in `\eqref{Geq:F}` (`multiUAV_draft.tex:724-733`)

- **Source statement**: Writes $F^r_{l,m}[n] + \nabla_{\|\bm q_m[n]-\mathbf{w}_k\|^2} F_{l,m}[n]|_{\bm q_m[n]=\bm q_m^r[n]}(\|\bm q_m[n]-\mathbf{w}_k\|_2^2 - \|\bm q_m^r[n]-\mathbf{w}_k\|_2^2)$ with $\nabla_{\|\bm q_m[n]-\mathbf{w}_k\|^2} F_{l,m}[n]|_{\bm q_m^r[n]} = \sum_{k \in \mathcal{K}_l} -\frac{\eta_{l,m}[n]\gamma\sqrt{p_k[n]\beta_0}}{2(H^2 + \|\bm q_m^r[n]-\mathbf{w}_k\|_2^2)^{(\gamma+4)/4}}$, factoring the sum over $k \in \mathcal{K}_l$ outside the squared-distance difference (leaving $k$ unbound on the right-hand side).
- **Counterexample**: On `fTermNet` ($M = L = N = 1, K_0 = 2, H = 1, \gamma = 4, \beta_0 = 1, \varepsilon_0 = 1/2$, $\mathbf{w}_0 = (0,0)$, $\mathbf{w}_1 = (1,0)$, $p = (0,1)$, $\eta = 1$, $\mathbf{q}^r \equiv (2,0)$, $\mathbf{q} \equiv (0,0)$), the summed derivative factor is $-1/2$, so both literal readings (`literalFTermLowerBoundAt 0` with $k = 0$ and `literalFTermLowerBoundSum` multiplying by $\sum_k \Delta_k = -4$) evaluate to $3 > 1 = F_{0,0}[0]$, falsifying the lower bound $F \ge F^{\mathrm{lb}}$ (`erratum10_fTerm_factored_sum_false`).
- **Repair**: `fTermLowerBound` (`TrajectorySCA.lean`) pairs each $k$-th partial derivative with its own $k$-th squared-distance difference $\sum_{k \in \mathcal{K}_l} d_k (\|\bm q_m[n] - \mathbf{w}_k\|_2^2 - \|\bm q_m^r[n] - \mathbf{w}_k\|_2^2)$ (`fTerm_ge_fTermLowerBound`).
