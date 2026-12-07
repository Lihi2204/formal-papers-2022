# Modeling Gas Flow Directions as State Variables: Does it Provide More Flexibility to Power Systems?

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Junesoo Shin, Yannick Werner, and Jalal Kazempour**, *"Modeling Gas Flow Directions as State Variables: Does it Provide More Flexibility to Power Systems?"* (`arXiv:2204.11246v1`, 2022).

## Formalization Notes

The notes below record five equation-level indexing and sign discrepancies observed in the compiled LaTeX equations of **Junesoo Shin, Yannick Werner, and Jalal Kazempour**, *"Modeling Gas Flow Directions as State Variables: Does it Provide More Flexibility to Power Systems?"*, `arXiv:2204.11246v1` (2022-04-24). In each case, both the literal compiled predicate (with a Lean counterexample satisfying the paper's standing physical assumptions) and the standard physically intended formulation are formalized under `namespace Papers.arxiv_2204_11246`.

---

### 1. Pipeline Incidence Summation in Nodal Gas Balance Equations `(6)` and `(10)`

- **Source location**: `2-Model.tex`, lines 79–80 and lines 133–134, in `arXiv:2204.11246v1`.
- **Note**: In the unidirectional model, `\mathcal{Z}` contains one ordered pair `(m, u)` per physical pipeline oriented from `m` to `u` (`2-Model.tex`, lines 54–58; `4-Analysis.tex`, line 108). Equation `\label{LP_gas_bal}` writes the pipeline term at node `m` as
  \[
  -\sum_{u: (m, u) \in \mathcal{Z}} \left(q_{m,u,t}^{\mathrm{in}} - q_{m,u,t}^{\mathrm{out}}\right),
  \]
  and `\label{MILP_gas_bal}` writes
  \[
  -\sum_{u: (m, u) \in \mathcal{Z}} \left(q_{m,u,t}^{\mathrm{in}} - q_{m,u,t}^{\mathrm{out}} + q_{u,m,t}^{\mathrm{in}} - q_{u,m,t}^{\mathrm{out}}\right).
  \]
  Because the linepack state equation `\label{LP:h2}` (respectively `\label{MILP:h2}`) equates the summand on each pipeline `(m, u) \in \mathcal{Z}` to `h_{m,u,t} - h_{m,u,t-1}`, summing either literal balance over `t = 1, \dots, |\mathcal{T}|` at a fixed node `m` and applying terminal non-depletion `H_{m,u}^0 \leq h_{m,u,|\mathcal{T}|}` yields
  \[
  \sum_{t \in \mathcal{T}} \left(\sum_{k \in \mathcal{A}_m^{\mathrm{K}}} g_{k,t} - \sum_{i \in \mathcal{A}_m^{\mathrm{G}}} \eta_i p_{i,t} - \sum_{d \in \mathcal{A}_m^{\mathrm{DG}}} D_{d,t}^{\mathrm{G}}\right) = \sum_{u: (m, u) \in \mathcal{Z}} \left(h_{m,u,|\mathcal{T}|} - H_{m,u}^0\right) \geq 0.
  \]
  Consequently, under the literal summation index, no gas node `m` without a co-located gas supplier (`\mathcal{A}_m^{\mathrm{K}} = \emptyset`) and with nonnegative GFPP fuel consumption can serve any positive gas demand over the planning horizon (`q_{m,u,t}^{\mathrm{out}}` is credited back to sending node `m` rather than receiving node `u`).
- **Lean counterexamples and obstruction theorems**:
  - `Papers.arxiv_2204_11246.literalGasBalanceUni_nonpos_demand_of_no_supplier` and `Papers.arxiv_2204_11246.literalGasBalanceBi_nonpos_demand_of_no_supplier` (`Papers/arxiv_2204_11246/FormulationDiscrepancies.lean`).
  - `Papers.arxiv_2204_11246.twoNodeDemand_no_literalUni` and `Papers.arxiv_2204_11246.twoNodeDemand_no_literalBi` on the two-node passive gas network `twoNodeDemandGasNetwork` (`0 < prMin < prMax`, `gMax > 0`, `K > 0`, `S > 0`, `H^0 > 0`, supplier at node `0`, positive gas load at node `1`).
- **Formalized statement**: Route forward inflow `q_{m,u,t}^{\mathrm{in}}` out of `m` and forward outflow `q_{v,m,t}^{\mathrm{out}}` into `m` (`netPipelineOutflowUni`, `IsGasBalanceUni`), and in the bidirectional model include reverse outflow `q_{u,m,t}^{\mathrm{out}}` into `m` and reverse inflow `q_{m,v,t}^{\mathrm{in}}` out of `m` (`netPipelineOutflowBi`, `IsGasBalanceBi` in `Formulation.lean`), verified feasible on `twoNodeDemandGasNetwork` (`twoNodeDemand_repairedUni_feasible`) and satisfying network-wide mass conservation (`sum_node_gasBalanceUni`, `sum_node_gasBalanceBi`).

---

### 2. Passive-Pipeline Scope of Compressor Inequality `(2c)` in the Bidirectional Model

- **Source location**: `2-Model.tex`, lines 39–43, and `3-Tight_approx.tex`, Table 2 (`\label{Table:LPvsMILP}`, line 103), in `arXiv:2204.11246v1`.
- **Note**: Constraint `\label{g3}` enforces `pr_{u,t} \leq \Gamma_{m,u} pr_{m,t}` for all `(m, u) \in \mathcal{Z}, t`, with `\Gamma_{m,u} > 1` on pipelines hosting compressors and `\Gamma_{m,u} = 1` on passive pipelines, and Table 2 includes `\eqref{common_gas_constraints}` in the bidirectional model. On any passive pipeline (`\Gamma_{m,u} = 1`), `pr_{u,t} \leq pr_{m,t}` holds for all `t`. With nonnegative physical pressures, `pr_{m,t}^2 - pr_{u,t}^2 \geq 0`, so the signed Weymouth equation `\label{eq:MILP_Weymouth}` (`q_{m,u,t} |q_{m,u,t}| = K_{m,u}^2 (pr_{m,t}^2 - pr_{u,t}^2)`) and the tightened bidirectional constraints `\label{MILP_issue10}` / `\label{MILP_issue12}` force `q_{m,u,t} \geq 0` (`q_{m,u,t}^- = 0`), precluding reverse gas flow (`q_{m,u,t} < 0`) on passive pipelines. Similarly, in `2-Model.tex` line 123 the text notes that compressor pipelines are not governed by the Weymouth pressure-drop law because gas flows from lower pressure to higher pressure.
- **Lean counterexamples and obstruction theorems**:
  - `Papers.arxiv_2204_11246.literalCompressorBounded_nonneg_weymouthBi` and `Papers.arxiv_2204_11246.literalCompressorBounded_nonneg_literalWeymouthBi` (`Papers/arxiv_2204_11246/FormulationDiscrepancies.lean`).
  - `Papers.arxiv_2204_11246.twoNodeReverse_no_literalBi` on `twoNodeReverseGasNetwork` (passive pipeline `(0, 1)` with `\Gamma = 1`, supplier at node `1`, positive demand at node `0`).
- **Formalized statement**: Restrict the compressor ratio inequality `pr_{u,t} \leq \Gamma_{m,u} pr_{m,t}` to active compressor pipelines `\Gamma_{m,u} \neq 1` (`IsActiveCompressorBounded`, matching `\label{MILP:q6}`), and scope Weymouth and pressure-drop tightening constraints to passive pipelines `\Gamma_{m,u} = 1` (`IsWeymouthUni`, `IsWeymouthBi`, `IsTightenedUni`, `IsEdgeLinearTightenedBi`, `IsWeymouthOuterBi`), verified feasible with reverse flow on `twoNodeReverseGasNetwork` (`twoNodeReverse_activeBi_feasible`).

---

### 3. Node-Only Indexing of Binary-Expansion Auxiliary Variables `\phi_{m,t}` in `(13)` and `(15)`

- **Source location**: `3-Tight_approx.tex`, lines 32–47 (`\label{MILP_additional_constraints}`, `\label{MILP_issue3}`–`\label{MILP_issue8}`, Equations `(13a)`–`(13f)`), lines 68–70 (`\label{MILP_additional_constraints2}`, `\label{MILP_issue11}`–`\label{MILP_issue12}`, Equations `(15a)`–`(15b)`), and Table 2 (`\label{Table:LPvsMILP}`, line 113), in `arXiv:2204.11246v1`.
- **Note**: To linearize the bilinear products `pr_{m,t} y_{m,u,t}` and `pr_{u,t} y_{m,u,t}` in `\label{MILP_issue1}`–`\label{MILP_issue2}` (`(12a)`–`(12b)`) and `\label{MILP_issue9}`–`\label{MILP_issue10}` (`(14a)`–`(14b)`), equations `\label{MILP_issue5}`–`\label{MILP_issue8}` introduce auxiliary variables `\phi_{m,t}` and `\phi_{u,t}` indexed only by gas node and time period rather than by pipeline `(m, u)`. For binary `y_{m,u,t} \in \{0, 1\}`, constraints `\label{MILP_issue5}`–`\label{MILP_issue8}` uniquely force `\phi_{m,t} = pr_{m,t} y_{m,u,t}` and `\phi_{u,t} = pr_{u,t} y_{m,u,t}` on every pipeline `(m, u) \in \mathcal{Z}`. Whenever two passive pipelines `e_1, e_2 \in \mathcal{Z}` share a node `m` with nonzero pressure `pr_{m,t} \neq 0`, this forces `y_{e_1, t} = y_{e_2, t}`, and by walk induction across any connected passive gas network with positive pressures all pipelines are forced to share a single global binary indicator `y_{e,t}` at each period `t`, so `\label{MILP_additional_constraints}` is stricter than `\label{MILP_issue1}`–`\label{MILP_issue2}`.
- **Lean counterexamples and obstruction theorems**:
  - `Papers.arxiv_2204_11246.nodeLinearTightened_eq_y_of_shared_node` and `Papers.arxiv_2204_11246.literalNodeLinearTightened_y_eq_on_connected` (`Papers/arxiv_2204_11246/BinaryExpansion.lean`).
  - `Papers.arxiv_2204_11246.threeNodePhiSchedule_feasible` and `Papers.arxiv_2204_11246.threeNodePhiSchedule_not_nodeLinearTightened` on the three-node radial network `threeNodePhiGasNetwork` (`pr = (12, 10, 13)`, `y_{(0,1)} = 1`, `y_{(1,2)} = 0`).
- **Formalized statement**: Index the binary-expansion auxiliary variables per pipeline as `\phi_{m,u,t}^{\mathrm{src}}` and `\phi_{m,u,t}^{\mathrm{dst}}` (`TightenedBiSchedule`, `IsEdgeLinearTightenedBi` in `BinaryExpansion.lean`), for which exact multi-pipeline equivalence with the bilinear system `IsBilinearTightenedBi` holds (`exists_isEdgeLinearTightenedBi_iff`, `threeNodePhiSchedule_edgeLinearTightened`).

---

### 4. Node-Index Filters `m > u` / `m < u` and Shared Linearization Points in `(22a)`–`(22b)`

- **Source location**: `6-Appendix.tex`, lines 68–74 (`\label{MILP_flow_approx}`, Equations `(22a)`–`(22b)`), in `arXiv:2204.11246v1`.
- **Note**: In `\label{MILP6}` (`(22a)`), the forward Weymouth tangent plane upper-bounding `q_{m,u,t}^+` with radicand `PR_{m,v}^2 - PR_{u,v}^2` is quantified over `\{(m, u) \in \mathcal{Z} \mid m > u\}`, while in `\label{MILP7}` (`(22b)`) the reverse Weymouth tangent plane upper-bounding `q_{m,u,t}^-` with radicand `PR_{u,v}^2 - PR_{m,v}^2` is quantified over `\{(m, u) \in \mathcal{Z} \mid m < u\}`. Because `\mathcal{Z}` contains one pair `(m, u)` per pipeline, any pipeline with `m < u` (such as `(m_4, m_5)`, `(m_6, m_8)`, and `(m_{10}, m_{11})`) has `q_{m,u,t}^+` unconstrained by `\label{MILP6}`, any pipeline with `m > u` has `q_{m,u,t}^-` unconstrained by `\label{MILP7}`, and a single pressure pair `(PR_{m,v}, PR_{u,v})` cannot simultaneously satisfy `PR_{m,v}^2 - PR_{u,v}^2 > 0` and `PR_{u,v}^2 - PR_{m,v}^2 > 0`.
- **Lean counterexamples and obstruction theorems**:
  - `Papers.arxiv_2204_11246.not_both_radicands_pos`, `Papers.arxiv_2204_11246.literalWeymouthOuterBi_unconstrained_qPos_of_lt`, `Papers.arxiv_2204_11246.literalWeymouthOuterBi_unconstrained_qNeg_of_gt`, and `Papers.arxiv_2204_11246.twoNodeOrderCounterexample_literalOuterBi_and_violates_weymouth` (`Papers/arxiv_2204_11246/WeymouthApproximation.lean`).
- **Formalized statement**: Quantify both `\label{MILP6}` and `\label{MILP7}` across all passive pipelines `(m, u) \in \mathcal{Z}` using pressure-ordered forward linearization points (`PR^{\mathrm{src}} > PR^{\mathrm{dst}} \geq 0` in `ptsFwd`) and reverse linearization points (`PR^{\mathrm{src}} > PR^{\mathrm{dst}} \geq 0` in `ptsRev`) (`IsWeymouthOuterBi`, proved to be a sound outer relaxation of exact bidirectional Weymouth physics in `IsWeymouthBi.isWeymouthOuterBi`).

---

### 5. Unsigned Flow Square and Signed Denominator in Relative Error Formula `(16)`

- **Source location**: `4-Analysis.tex`, lines 100–103 (`\label{eq:Delta}`, Equation `(16)`) and lines 105–107 (`\label{eq:Xi}`, Equation `(17)`), in `arXiv:2204.11246v1`.
- **Note**: Section 4.4 defines the post-solve Weymouth relative approximation error for both unidirectional and bidirectional models as
  \[
  \Delta_{m,u,t} = \frac{\lvert q_{m,u,t}^{*2} - K_{m,u}^2 (pr_{m,t}^{*2} - pr_{u,t}^{*2}) \rvert}{K_{m,u}^2 (pr_{m,t}^{*2} - pr_{u,t}^{*2})}.
  \]
  When a bidirectional pipeline operates in reverse flow (`q_{m,u,t}^* < 0` and `0 \leq pr_{m,t}^* < pr_{u,t}^*`) and satisfies the exact bidirectional Weymouth equation `q_{m,u,t}^* \lvert q_{m,u,t}^* \rvert = K_{m,u}^2 (pr_{m,t}^{*2} - pr_{u,t}^{*2})` with zero approximation error, we have `q_{m,u,t}^{*2} = -K_{m,u}^2 (pr_{m,t}^{*2} - pr_{u,t}^{*2}) > 0`, so the literal formula evaluates to `\Delta_{m,u,t} = -2 \neq 0` and contributes `\Delta_{m,u,t}^2 = 4` to the NRMSE `\Xi`.
- **Lean counterexamples and obstruction theorems**:
  - `Papers.arxiv_2204_11246.literalWeymouthRelError_eq_neg_two_of_exact_reverse` and `Papers.arxiv_2204_11246.twoNodeReverse_weymouthNRMSE_discrepancy` (`Papers/arxiv_2204_11246/ApproximationAnalysis.lean`).
- **Formalized statement**: Replace the unsigned square and signed denominator by the signed Weymouth residual and denominator magnitude
  \[
  \Delta_{m,u,t}^{\mathrm{signed}} = \frac{\lvert q_{m,u,t}^* \lvert q_{m,u,t}^* \rvert - K_{m,u}^2 (pr_{m,t}^{*2} - pr_{u,t}^{*2}) \rvert}{K_{m,u}^2 \lvert pr_{m,t}^{*2} - pr_{u,t}^{*2} \rvert}
  \]
  (`signedWeymouthRelError`), which agrees identically with `\label{eq:Delta}` on forward flows (`literalWeymouthRelError_eq_signed_of_forward`), is nonnegative (`signedWeymouthRelError_nonneg`), and vanishes if and only if `(q^*, pr_m^*, pr_u^*)` satisfies the exact signed Weymouth equation `\label{eq:MILP_Weymouth}` (`signedWeymouthRelError_eq_zero_iff`).

## Source & Attribution

- **Title**: *Modeling Gas Flow Directions as State Variables: Does it Provide More Flexibility to Power Systems?*
- **Author(s)**: Junesoo Shin, Yannick Werner, Jalal Kazempour
- **Copyright**: Copyright © 2022 Junesoo Shin, Yannick Werner, Jalal Kazempour (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.11246 (`arXiv:2204.11246v1`, submitted 2022-04-24); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations in `Papers.arxiv_2204_11246` are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external pillar axioms and no open-conjecture hypotheses:

- **Mathematical optimization and analytical scope formalized**: Every mathematical formulation, relaxation, linearization, and analytical claim in Sections 1–5 and Appendices A–C of `arXiv:2204.11246v1` is formalized on canonical `ℝ`, `Finset`, `SimpleGraph`, and Lorentz second-order cone (`ProperCone.secondOrderCone`) carriers:
  1. The compact co-optimization structure (`2-Model.tex` §2.1), the lossless DC power network (`6-Appendix.tex` Appendices A–B), common gas network bounds, exact unidirectional and signed bidirectional Weymouth steady-state gas flow equations, intertemporal linepack dynamics, Big-$M$ flow-direction splitting, incidence nodal gas conservation, and unidirectional-to-bidirectional schedule embedding (`2-Model.tex` §§2.2–2.4).
  2. Convexity of the split Weymouth cone relaxation via `ProperCone.secondOrderCone`, non-convexity of the exact Weymouth equality manifolds, first-order Taylor hyperplane derivation and exact Cauchy–Schwarz outer approximation with ray-collinearity tightness (`6-Appendix.tex` Appendix C), formal proofs of the untightened reverse-pressure and zero-head-loss physics violations, and a Pythagorean-triple convex-hull theorem showing why zero-flow positive-pressure-difference points arise in any convex relaxation of bidirectional Weymouth physics (`3-Tight_approx.tex` §3).
  3. Tightened unidirectional linear inequalities, bilinear bidirectional pressure-direction constraints, Big-$M$ binary-expansion exactness and auxiliary-variable uniqueness, and exact consistency between scheduled MILP gas flow directions and steady-state flows recalculated from optimal nodal pressures via the non-convex Weymouth equation (`1-Intro.tex`, `3-Tight_approx.tex`, `5-Conclusion.tex`).
  4. The assembled unidirectional linear program (LP) and bidirectional mixed-integer linear program (MILP) (`3-Tight_approx.tex` Table 2), LP convexity, optimal operational cost dominance of the bidirectional MILP over the unidirectional LP, two-stage rolling-horizon concatenation with midpoint linepack handoff (`4-Analysis.tex` §4), cumulative linepack charging and discharging conservation (`4-Analysis.tex` §4.3), and post-solve relative Weymouth approximation error $\Delta_{m,u,t}$ and normalized root mean square error $\Xi$ (`4-Analysis.tex` §4.4).
  5. Explicit analytical counterparts of the qualitative case-study findings (`1-Intro.tex`, `4-Analysis.tex` §§4.1–4.3, `5-Conclusion.tex`) proved unconditionally on coupled DC power and gas networks over both a three-node radial tree (`SimpleGraph.IsTree`) with gas suppliers at opposite leaves—showing strictly lower operational cost and higher gas-fired power plant (GFPP) electricity demand share than **every** predetermined one-way orientation of the tree—and a three-node cyclic meshed network (`SimpleGraph.Connected ∧ ¬SimpleGraph.IsAcyclic`) obtained by adjoining a loop-closing pipeline—showing strictly lower operational cost, higher GFPP demand share, and strictly higher cumulative linepack charging and discharging.
- **Empirical benchmark data outside formal proof scope**: The numerical parameter tables of the external 24-bus IEEE / 12-node natural gas case study hosted in online companion repositories and the Gurobi 9.1.0 runtime and percentage plots (`images/*.png`, which are not included in the `arXiv:2204.11246v1` LaTeX archive) are empirical computational artifacts rather than self-contained mathematical theorems. Five equation-level indexing and sign discrepancies in the compiled LaTeX equations of `arXiv:2204.11246v1` are formalized in both literal (with counterexamples) and physically amended forms and documented in `## Formalization Notes`.

## Section-to-Module Mapping

| Source section / appendix (`arXiv:2204.11246v1`) | Lean module | Principal declarations |
|:--- |:--- |:--- |
| §2.1 Compact co-optimization; Appendices A–B Objective & DC power constraints; §§2.2–2.4 Gas bounds, exact Weymouth, linepack, Big-$M$ flow splitting, nodal gas balance | `Papers/arxiv_2204_11246/Formulation.lean` | `CompactProgram`, `IsCompactFeasible`, `sInf_compactObjective_le_of_embed`, `PowerNetwork`, `IsPowerFeasible`, `convex_isPowerFeasible`, `sum_bus_power_balance`, `GasNetwork`, `underlyingGraph`, `weymouthFlow`, `weymouth_signed_sq_iff`, `IsLinepackUni`, `IsFlowSplitBi`, `IsGasBalanceUni`, `IsGasBalanceBi`, `sum_node_gasBalanceUni`, `sum_node_gasBalanceBi`, `uniCompactProgram`, `toBidirectional_feasible` |
| §§2.2–2.4 Compiled-equation discrepancies on `\eqref{LP_gas_bal}`, `\eqref{MILP_gas_bal}`, and `\eqref{g3}` | `Papers/arxiv_2204_11246/FormulationDiscrepancies.lean` | `literalGasBalanceUni_nonpos_demand_of_no_supplier`, `literalGasBalanceBi_nonpos_demand_of_no_supplier`, `twoNodeDemand_no_literalUni`, `twoNodeDemand_repairedUni_feasible`, `literalCompressorBounded_nonneg_weymouthBi`, `twoNodeReverse_no_literalBi`, `twoNodeReverse_activeBi_feasible` |
| Appendix C Weymouth split relaxation, Taylor outer approximation, `\eqref{MILP_flow_approx}`; §3 Untightened physics violations & convexity analysis | `Papers/arxiv_2204_11246/WeymouthApproximation.lean` | `weymouthConeBound`, `weymouth_relaxed_iff_mem_secondOrderCone`, `convex_weymouthHypograph`, `not_convex_exactWeymouthBi`, `weymouthTangentRHS`, `weymouthConeBound_le_weymouthTangentRHS`, `weymouthConeBound_eq_weymouthTangentRHS_iff`, `untightened_exists_reversePressure_posFlow`, `untightened_exists_equalPressure_posFlow`, `convex_relaxation_contains_zeroFlow_posPressureDiff`, `IsWeymouthOuterBi`, `IsWeymouthBi.isWeymouthOuterBi` |
| §3 Tightened unidirectional & bidirectional constraints, Big-$M$ binary expansion, `\phi` indexing analysis, Weymouth flow-direction consistency | `Papers/arxiv_2204_11246/BinaryExpansion.lean` | `IsTightenedUni`, `tightenedUni_weymouthFlow_pos_of_q_pos`, `IsBilinearTightenedBi`, `isMcCormickBinaryEnvelope_iff_eq_mul`, `exists_isLinearTightenedEdge_iff`, `literalNodeLinearTightened_y_eq_on_connected`, `threeNodePhiSchedule_not_nodeLinearTightened`, `TightenedBiSchedule`, `IsEdgeLinearTightenedBi`, `exists_isEdgeLinearTightenedBi_iff`, `tightenedBi_flow_direction_consistent` |
| §3 Table 2 assembled LP & MILP models; §4 Rolling-horizon split; §4.3 Linepack charge/discharge; §4.4 Approximation error $\Delta_{m,u,t}$ & NRMSE $\Xi$ | `Papers/arxiv_2204_11246/ApproximationAnalysis.lean` | `IsApproxUniFeasible`, `IsApproxBiFeasible`, `convex_isApproxUniFeasible`, `IsApproxUniFeasible.toApproxBiFeasible`, `sInf_approxBiCostSet_le_sInf_approxUniCostSet`, `approxBi_weymouthFlow_direction_consistent`, `concat_isApproxBiFeasible`, `pipelineLinepackCharge_sub_discharge`, `totalLinepackDischarge_le_totalLinepackCharge_of_bi`, `literalWeymouthRelError`, `signedWeymouthRelError`, `weymouthNRMSE`, `weymouthNRMSE_eq_zero_iff` |
| §1, §§4.1–4.3, §5 Radial (`SimpleGraph.IsTree`) and meshed (`Connected ∧ ¬IsAcyclic`) flexibility, GFPP demand share, and linepack utilization | `Papers/arxiv_2204_11246/FlexibilityCaseStudy.lean` | `radialPipelines`, `meshedPipelines`, `meshedPipelines_erase_chord`, `isTree_underlyingGraph_radialPipelines`, `not_isAcyclic_underlyingGraph_meshedPipelines`, `gfppDemandShare`, `radialFlex_uni_strictly_costlier_all_orientations`, `sInf_approxBi_lt_sInf_approxUni_radial`, `meshedFlex_sInf_bi_lt_uni`, `meshedFlex_gfppShare_gt`, `meshedFlex_linepack_utilization_gt` |
| Paper umbrella | `Papers/arxiv_2204_11246.lean` | Re-exports all six modules under `namespace Papers.arxiv_2204_11246` |
