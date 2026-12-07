# Market mechanism to enable grid-aware dispatch of Aggregators in radial distribution networks

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical power-flow models, convex inner approximation (CIA),
two-step grid-aware aggregator market mechanism, and robust extension in:

> Nawaf Nazir and Mads Almassalkhi, *"Market mechanism to enable grid-aware dispatch of Aggregators
> in radial distribution networks"*, `arXiv:2207.04528v1` (staged LaTeX source `bare_conf.tex`,
> dated 2022-07-10).

## Source & Attribution

- **Title**: Market mechanism to enable grid-aware dispatch of Aggregators in radial distribution
  networks
- **Authors**: Nawaf Nazir, Mads Almassalkhi
- **Copyright**: Copyright © 2022 Nawaf Nazir and Mads Almassalkhi (retained under the Creative
  Commons Attribution 4.0 International license)
- **Source**: <https://arxiv.org/abs/2207.04528> (`arXiv:2207.04528v1`, dated 2022-07-10, staged
  source `bare_conf.tex`; accepted for presentation in the 11th Bulk Power Systems Dynamics and
  Control Symposium, July 25–30, 2022, Banff, Canada)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  <https://creativecommons.org/licenses/by/4.0/>
  (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source work is provided under CC BY 4.0 without warranties of
  any kind (see Section 5 of the CC BY 4.0 legal code at
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules in `Papers/arxiv_2207_04528/*.lean`
  and the accompanying `README.md` (`## Formalization Notes`)
  are an AI-generated Lean 4 mathematical formalization adapted from the source preprint.
  Mathematical models, optimization formulations, structural properties, and formalization notes
  have been translated and formalized in Lean 4; no endorsement by or affiliation with the
  original authors or copyright holders is implied.

## Scope

- **Formalized (Sections II–V mathematical models and structural results)**:
  - Radial distribution network model as a rooted tree (`SimpleGraph.IsTree`) with fixed substation
    voltage $v_0 > 0$, complex branch impedances $z_{ij} = r_{ij} + \mathbf{i} x_{ij}$, exact
    nonlinear AC *DistFlow* equations `(eq:dist_flow)` (`(eq:volt_rel)`–`(eq:curr_rel)`),
    *LinDist* linear approximation, SOCP convex relaxation, canonical
    `PaperLib.Optimization.BranchFlow` bridges, and non-convex slack minimization `(NLP)`
    (Section II).
  - Exact two-node counterexamples demonstrating that *LinDist* overestimates the admissible lower
    active-power injection bound and that the SOCP relaxation admits active-power injections
    violating exact *DistFlow* voltage limits (Section II-B).
  - Unsigned $(N+1)\times N$ node-branch incidence matrix $B$, block identity
    $[0_N \;\; I_N] B - I_N = A$, matrix-vector *DistFlow* equivalence
    `(eq:final_volt_rel)`–`(eq:P_relation)`, invertibility and nonnegativity of $C = (I_N - A)^{-1}$
    and $D_R$, positive semidefiniteness and definiteness of $M_p = 2 C^\top R C$ and of the
    branch-current Hessian $\mathbf{H}_{e,ij}$, global first-order convexity lower bound and exact
    second-order Taylor remainder for $l(P, Q, v) = (P^2 + Q^2)/v$, overvoltage branch-current
    upper bound (and sharpness witness `branchCurrentFn_exceeds_soundUpper_of_lt_v0` for $v^0 \le v$),
    CIA bound enclosure `(eq:CIA_bounds)`, 8-corner quadratic maximum $\psi_{ij}$, Brouwer
    fixed-point existence of exact nonlinear *DistFlow* solutions (`exists_distFlowSolution`),
    hyper-rectangle active-power admissibility (`mem_hyperrectangle`, `mem_hyperrectangle_distFlow`,
    `bare_conf.tex:752`), and convexity of both the literal and sound CIA feasible sets
    (Section III).
  - Two-step day-ahead aggregator market `(P1)` and `(P2)`, linear proxy-enclosure and Brouwer
    fixed-point exact nonlinear existence bridges to `(NLP)` and *DistFlow*, convexity of `(P1)`,
    `(P2)`, `(ROB-P1)`, and `(ROB-P2)`, two-step zero-slack optimality linkage, nodal price
    prioritization in optimal `(P2)` allocations, uniform nodal clearing price, auction equilibrium
    characterization (Definition 2.1), DNO revenue `(eq:revenue)`, exact disturbance-shift
    equivalence of `(ROB-P1)`/`(ROB-P2)`, ray admissibility under bounded disturbances
    (`robP2SoundNonneg_ray_exists_distFlow_admissible`), and capacity-reserve comparison between
    `(ROB-P2)` and deterministic `(P2)` (Sections IV–V).
  - Non-degenerate 4-bus branching radial feeder witness with positive flows, zero slack, positive
    clearing prices/revenue, positive demand disturbance, and Brouwer fixed-point exact nonlinear
    *DistFlow* solution existence (`fourNode_exact_distFlow_existence_witness`), congested
    multi-aggregator Step 2 optimality witness, and compiling counterexamples for all three
    compiled-TeX discrepancies documented under `## Formalization Notes`.
- **Outside formalization scope**: Empirical IEEE-13, IEEE-37, and IEEE-123 numerical case studies,
  external feeder datasets, solver figures, narrative discussion in Sections I, IV-B1/B2, V-A1, and
  VI, and the prose-only lower-flexibility counterparts ($s_i^-$, $p_{m,i}^-$, $D_i^-$) mentioned
  without displayed equations or objective/sign conventions (`bare_conf.tex:630, 814, 948, 963`;
  note that `IsCIASoundFeasible.mem_hyperrectangle` and `mem_hyperrectangle_distFlow` already cover
  arbitrary interval ranges $[p_{\mathrm{lo}}, p_{\mathrm{hi}}]$).

## Section-to-Module Map

| Source section (`bare_conf.tex`) | Lean module | Key declarations |
| :--- | :--- | :--- |
| Section II-A (`sec:math_model`), `(eq:dist_flow)`, `(NLP)` | `Papers.arxiv_2207_04528.Defs`, `RadialNetwork` | `RadialNetwork`, `NetworkLimits`, `isTree_toSimpleGraph`, `IsDistFlowSolution`, `IsNLPFeasible`, `zero_slack_isNLPFeasible_iff` |
| Section II-B (*LinDist* & SOCP), Section III `(eq:final_volt_rel)`–`(eq:P_relation)` | `Papers.arxiv_2207_04528.RadialNetwork`, `Counterexamples` | `incidenceMatrix`, `nonRootProjection_mul_incidenceMatrix_sub_one`, `IsLinDistSolution`, `IsSOCPRelaxationSolution`, `distFlowLinear_iff_vectorForm`, `matrixMp_eq_linDistFlowMatrix`, `linDist_overestimates_lower_injection_limit`, `socp_overestimates_hosting_capacity` |
| Section III, `(eq:T_exp)`–`(eq:l_lower)` | `Papers.arxiv_2207_04528.CurrentBounds`, `Counterexamples` | `NominalBranchPoint`, `hessian_posSemidef`, `firstOrder_le_branchCurrentFn`, `psi`, `abs_secondOrderApprox_le_sound`, `branchCurrentFn_le_soundUpper_of_v0_le`, `branchCurrentFn_exceeds_soundUpper_of_lt_v0` |
| Section III, `(eq:CIA_bounds)`–`(eq:l_lower)`, line 752 | `Papers.arxiv_2207_04528.ConvexInnerApprox` | `cia_encloses_distFlow`, `IsCIAFeasible`, `IsCIASoundFeasible`, `convex_isCIAFeasible`, `convex_isCIASoundFeasible`, `IsCIASoundFeasible.exists_distFlowSolution`, `IsCIASoundFeasible.mem_hyperrectangle`, `IsCIASoundFeasible.mem_hyperrectangle_distFlow` |
| Section II Def. 2.1, Section IV `(P1)`, `(P2)`, `(eq:revenue)` | `Papers.arxiv_2207_04528.MarketMechanism` | `AggregatorMarket`, `IsP1Feasible`, `IsP1Feasible.toIsNLPFeasible`, `IsP1SoundFeasible.exists_isNLPFeasible`, `IsP2NonnegFeasible`, `IsP2SoundNonnegFeasible`, `IsP2SoundFeasible.exists_distFlow_admissible`, `convex_isP1Feasible`, `convex_isP2NonnegFeasible`, `zero_slack_p1_implies_full_bid_p2Optimal`, `p2_optimal_prioritizes_higher_price`, `nodalClearingPrice`, `p2_optimal_uniform_price_equilibrium`, `totalDNORevenue_le_p2Objective` |
| Section V `(ROB-P1)`, `(ROB-P2)` | `Papers.arxiv_2207_04528.RobustMarket` | `withDisturbance`, `IsRobP1Feasible`, `IsRobP2NonnegFeasible`, `IsRobP2SoundNonnegFeasible`, `IsRobP1SoundFeasible.exists_isNLPFeasible`, `IsRobP2SoundFeasible.exists_distFlow_admissible`, `isRobP2SoundNonnegFeasible_iff_withDisturbance`, `robP2Nonneg_ray_admissible`, `robP2SoundNonneg_ray_exists_distFlow_admissible`, `robP2Nonneg_feasible_yields_det_P2_with_reserve` |
| Joint intended-domain witnesses & source discrepancy counterexamples | `Papers.arxiv_2207_04528.Witnesses`, `Counterexamples` | `fourNodeBranchingFeeder`, `fourNode_joint_nonvacuity_witness`, `fourNode_exact_distFlow_existence_witness`, `congested_p2_price_prioritization_witness`, `erratum_l_upper_counterexample`, `erratum_p2_negative_cross_subsidy`, `erratum_p1_unexpanded_voltage_counterexample` |

## Formalization Notes

The notes below document three statement discrepancies observed in the compiled LaTeX source
`bare_conf.tex` of `arXiv:2207.04528v1` (dated 2022-07-10), along with their formal counterexamples
and repaired formulations:

### 1. One-sided linear term in the CIA squared-current upper bound `(eq:l_upper)`

- **Source location**: `arXiv:2207.04528v1` (`bare_conf.tex`, Section III, lines 745–747,
  `(eq:l_upper_1)` and `(eq:l_upper)`).
- **Discrepancy**: From `(eq:l_upper_1)`,
  $$l_{ij} \le l_{ij}^0 + \max\{2 |\mathbf{J}_{ij}^\top \boldsymbol{\delta}_{ij}|,\, |\boldsymbol{\delta}_{ij}^\top \mathbf{H}_{e,ij} \boldsymbol{\delta}_{ij}|\},$$
  the source writes `(eq:l_upper)` as
  $$l_{ij} \le l_{ij}^0 + \max\{2 |\mathbf{J}_{ij+}^\top \boldsymbol{\delta}_{ij}^+ + \mathbf{J}_{ij-}^\top \boldsymbol{\delta}_{ij}^-|,\, \psi_{ij}\} \le l_{\mathrm{ub},ij}.$$
  Because $\mathbf{J}_{ij}^\top \boldsymbol{\delta}_{ij}$ lies in the interval
  $[\mathbf{J}_{ij+}^\top \boldsymbol{\delta}_{ij}^- + \mathbf{J}_{ij-}^\top \boldsymbol{\delta}_{ij}^+,\, \mathbf{J}_{ij+}^\top \boldsymbol{\delta}_{ij}^+ + \mathbf{J}_{ij-}^\top \boldsymbol{\delta}_{ij}^-]$,
  its absolute value $|\mathbf{J}_{ij}^\top \boldsymbol{\delta}_{ij}|$ is bounded by the maximum of
  the absolute values of *both* interval endpoints, not by the upper endpoint alone. When
  $\mathbf{J}_{ij+}^\top \boldsymbol{\delta}_{ij}^+ + \mathbf{J}_{ij-}^\top \boldsymbol{\delta}_{ij}^- = 0$
  and $\mathbf{J}_{ij}^\top \boldsymbol{\delta}_{ij} < 0$, the literal right-hand side of
  `(eq:l_upper)` can strictly underestimate both `(eq:l_upper_1)` and the exact nonlinear branch
  current $l_{ij}(P_{ij}, Q_{ij}, v_j) = (P_{ij}^2 + Q_{ij}^2)/v_j$.
- **Compiling Lean counterexample**:
  `Papers.arxiv_2207_04528.erratum_l_upper_counterexample` in `Counterexamples.lean` exhibits the
  valid positive-voltage nominal point $x^0 = (1, 0, 1)$ ($l^0 = 1$, $\mathbf{J} = (2, 0, -1)^\top$)
  and physical box $\boldsymbol{\delta}^- = (-3/4, 0, -3/4)^\top$,
  $\boldsymbol{\delta}^+ = (-3/8, 0, -3/4)^\top$ (corresponding to $P \in [1/4, 5/8]$, $Q = 0$,
  $v = 1/4 > 0$). Here $\mathbf{J}_+^\top \boldsymbol{\delta}^+ + \mathbf{J}_-^\top \boldsymbol{\delta}^- = 0$
  and $\psi \le 9/32$, so the literal `(eq:l_upper)` bound is at most $41/32 = 1.28125$, whereas
  the `(eq:l_upper_1)` bound at $\boldsymbol{\delta}^-$ is at least $5/2 = 2.5$ and the exact
  nonlinear branch current at $(P, Q, v) = (5/8, 0, 1/4)$ is $25/16 = 1.5625 > 41/32$.
- **Repaired statement**:
  `Papers.arxiv_2207_04528.NominalBranchPoint.abs_secondOrderApprox_le_sound` in
  `CurrentBounds.lean` and `Papers.arxiv_2207_04528.RadialNetwork.convex_isCIASoundFeasible` in
  `ConvexInnerApprox.lean` replace $|\mathbf{J}_+^\top \boldsymbol{\delta}^+ + \mathbf{J}_-^\top \boldsymbol{\delta}^-|$
  with $\max(|\mathbf{J}_+^\top \boldsymbol{\delta}^+ + \mathbf{J}_-^\top \boldsymbol{\delta}^-|,\, |\mathbf{J}_+^\top \boldsymbol{\delta}^- + \mathbf{J}_-^\top \boldsymbol{\delta}^+|)$,
  which is proved both to be a universally valid upper bound on the second-order approximation
  `(eq:T_exp)` and to define a convex feasible set. (The literal `(eq:l_upper)` constraint is also
  formalized as `IsCIAFeasible` and proved convex in `convex_isCIAFeasible`.)

### 2. Omitted nonnegativity constraint `0 ≤ p_{m,i}` in `(P2)` and `(ROB-P2)`

- **Source location**: `arXiv:2207.04528v1` (`bare_conf.tex`, Section IV-B lines 801–813 `(P2)`
  and Section V-A lines 949–961 `(ROB-P2)`).
- **Discrepancy**: The displayed constraints of `(P2)` and `(ROB-P2)` impose only the upper bid
  bound $p_{m,i}^{\mathrm{bid}} - p_{m,i} \ge 0$ without the lower bound $p_{m,i} \ge 0$
  (even though Section II-A specifies upper flexibility $p_g \in [0, p_g^+]$ and Section IV-B1
  interprets $p_{m,i}$ as a nonnegative fraction of each aggregator's capacity bid). Without
  $p_{m,i} \ge 0$, a lower-priced aggregator at a congested node can be assigned a negative
  capacity $p_{m_2,i} < 0$ to cancel a positive allocation $p_{m_1,i} > 0$ to a higher-priced
  aggregator at the same node, keeping the net nodal injection $\sum_m p_{m,i}$ unchanged and
  bypassing network limits while strictly increasing the `(P2)` objective.
- **Compiling Lean counterexample**:
  `Papers.arxiv_2207_04528.erratum_p2_negative_cross_subsidy` in `Counterexamples.lean` constructs
  a valid two-node radial feeder (`twoNodeFeeder`) with non-degenerate operational voltage limits
  $\underline{v} = 9/10 < 1 < 11/10 = \overline{v}$, current limit $\overline{l} = 1$, and two
  competing aggregators bidding $k_0 = 20$, $k_1 = 10$ with capacity bids $p^{\mathrm{bid}} = 2$.
  Because $V^+ = 1 + (1/5) p_0 \le 11/10$ restricts net positive injection to $p_{0,0} + p_{1,0} \le 1/2$,
  every nonnegative feasible allocation has objective at most $10$, whereas the literal
  `(P2)`-feasible (and `IsP2SoundFeasible`) allocation $p_{0,0} = 2$, $p_{1,0} = -2$ achieves
  objective $20 > 10$.
- **Repaired statement**:
  `Papers.arxiv_2207_04528.AggregatorMarket.IsP2NonnegFeasible`, `IsP2SoundNonnegFeasible`,
  `IsRobP2NonnegFeasible`, and `IsRobP2SoundNonnegFeasible` in `MarketMechanism.lean` and
  `RobustMarket.lean` add `∀ m i, 0 ≤ alloc m i`, under which convexity (`convex_isP2NonnegFeasible`,
  `convex_isP2SoundNonnegFeasible`, `convex_isRobP2NonnegFeasible`,
  `convex_isRobP2SoundNonnegFeasible`), nodal price prioritization
  (`p2_optimal_prioritizes_higher_price`, `p2Sound_optimal_prioritizes_higher_price`), uniform
  clearing-price equilibrium (`p2_optimal_uniform_price_equilibrium`,
  `p2Sound_optimal_uniform_price_equilibrium`), the DNO revenue bound
  (`totalDNORevenue_le_p2Objective`), ray admissibility (`robP2Nonneg_ray_admissible`,
  `robP2SoundNonneg_ray_admissible`), and capacity-reserve comparison
  (`robP2Nonneg_feasible_yields_det_P2_with_reserve`,
  `robP2SoundNonneg_feasible_yields_det_P2_with_reserve`) hold.

### 3. Voltage envelope notation in `(P1)` and `(ROB-P1)`

- **Source location**: `arXiv:2207.04528v1` (`bare_conf.tex`, Section IV-A line 778 `(eq:P1_V)`
  in `(P1)` and Section V-A line 942 `(eq:RP1_V)` in `(ROB-P1)`).
- **Discrepancy**: In `(P1)` and `(ROB-P1)`, the voltage limit is written
  $\underline{v}_i \le v_i \le \overline{v}_i$ using the unexpanded *DistFlow* voltage variable
  $v_i$ (which does not appear in the CIA equations `(eq:P_relation_1)`–`(eq:V_relation_2)`,
  `(eq:l_upper)`, `(eq:l_lower)`), whereas `(P2)` (line 808) and `(ROB-P2)` (line 956) write the
  CIA voltage envelope $\underline{V} \le V^-(p, q)$ and $V^+(p, q) \le \overline{V}$. Because
  $v_i$ is unconstrained by the CIA system, reading `(eq:P1_V)`/`(eq:RP1_V)` literally leaves
  $V^-, V^+$ unbounded and allows `(P1)` to certify zero slack `s^+ = 0` for injections that
  violate both the `(P2)` CIA voltage envelope and the exact non-convex `(NLP)` voltage limits.
- **Compiling Lean counterexample**:
  `Papers.arxiv_2207_04528.erratum_p1_unexpanded_voltage_counterexample` in `Counterexamples.lean`
  evaluates `twoNodeFeeder` with non-degenerate operational limits
  $\underline{v} = 9/10 < 1 < 11/10 = \overline{v}$, $\overline{l} = 10$, and a single aggregator
  bidding $p^{\mathrm{bid}} = 1$ ($P_L = 0, q = 0$). With an unconstrained vector $v = 1 \in [9/10, 11/10]$
  and $l_{\mathrm{lb}} = 0, l_{\mathrm{ub}} = 2 \le 10$, literal `(P1)` accepts zero slack $s^+ = 0$
  even under `IsCIASoundFeasible`; yet $V^+ = 6/5 > 11/10$, so both repaired `IsP1Feasible` (and
  full-bid `IsP2Feasible`) and exact non-convex `IsNLPFeasible` at $s^+ = 0$ are infeasible across
  all states.
- **Repaired statement**:
  `Papers.arxiv_2207_04528.AggregatorMarket.IsP1Feasible`, `IsP1SoundFeasible`, `IsRobP1Feasible`,
  and `IsRobP1SoundFeasible` in `MarketMechanism.lean` and `RobustMarket.lean` enforce the CIA
  voltage envelope $\underline{v}_i \le V_i^-(p, q)$ and $V_i^+(p, q) \le \overline{v}_i$, matching
  `(P2)`/`(ROB-P2)` and guaranteeing both exact equivalence at zero slack
  (`zero_slack_p1_iff_full_bid_p2`, `zero_slack_p1Sound_iff_full_bid_p2Sound`) and exact `(NLP)`
  enclosure (`IsP1Feasible.toIsNLPFeasible`, `IsP1SoundFeasible.toIsNLPFeasible`).

### 4. Minor notation remarks in Section III (`bare_conf.tex:688`)

- In `(eq:final_volt_rel)`–`(eq:P_relation)` (`bare_conf.tex:688`), $Z^2 := \mathrm{diag}\{z_{ij}^2\}$
  denotes the diagonal matrix of squared impedance magnitudes $|z_{ij}|^2 = r_{ij}^2 + x_{ij}^2$
  (matching `|z_{ij}|^2` in `(eq:volt_rel)` at line 605), formalized as `RadialNetwork.matrixZ2`.
- In line 688, $A := [0_N \;\; I_N] B - I_N$ holds directly when $B \in \mathbb{R}^{(N+1)\times N}$ is
  the unsigned node-branch incidence matrix ($B_{u, e} = 1$ if vertex $u$ is incident to branch $e$,
  and $0$ otherwise), formalized and proved in `RadialNetwork.nonRootProjection_mul_incidenceMatrix_sub_one`.

### 5. Exact nonlinear *DistFlow* existence and overvoltage guard (`bare_conf.tex:706–752, 773–813`)

- Because `(P1)`, `(P2)`, `(ROB-P1)`, and `(ROB-P2)` only enforce `l_ub ≤ l̄` without constraining
  `l̲ ≤ l_lb`, the exact *DistFlow* bridges assume `lim.lMin = 0` (matching physical squared
  branch-current lower limits `0 ≤ |I_{ij}|²`).
- Under the overvoltage regime `v⁰_j ≤ V^-_j`, every linear *DistFlow* state with
  `l_lb ≤ l ≤ l_ub` satisfies `v⁰_j ≤ v_j`, ensuring that the cubic Taylor remainder
  `((v⁰ - v)/v) · (1/2) δᵀ H_{e,ij} δ` in `branchCurrentFn_sub_secondOrderApprox` is nonpositive.
  Applying the Tychonoff–Brouwer fixed-point theorem (`PaperLib.Topology.FixedPoint.TychonoffBox`)
  on the box `[l_lb, l_ub]` then yields unconditional existence of exact nonlinear AC *DistFlow*
  solutions (`IsCIASoundFeasible.exists_distFlowSolution`, `mem_hyperrectangle_distFlow`,
  `IsP1SoundFeasible.exists_isNLPFeasible`, `IsP2SoundFeasible.exists_distFlow_admissible`,
  `IsRobP1SoundFeasible.exists_isNLPFeasible`, `IsRobP2SoundFeasible.exists_distFlow_admissible`,
  and `robP2SoundNonneg_ray_exists_distFlow_admissible`), witnessed non-vacuously by
  `fourNode_exact_distFlow_existence_witness`.
- Conversely, `branchCurrentFn_exceeds_soundUpper_of_lt_v0` in `Counterexamples.lean` proves that
  the overvoltage guard `v⁰ ≤ v` cannot be dropped from `branchCurrentFn_le_soundUpper_of_v0_le` or
  `IsCIASoundFeasible.branchCurrent_in_interval` when `v < v⁰`.
