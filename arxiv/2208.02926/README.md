# Lean 4 Formalization of `arXiv:2208.02926`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero
`sorry`s of the multi-objective scenario-based robust optimization model for green supplier
selection, order allocation, and cap-and-trade carbon regulation in a closed-loop supply chain from
Mirzaee, Samarghandi, and Willoughby (`arXiv:2208.02926`).

## Formalization Notes

Source inspected: Hossein Mirzaee, Hamed Samarghandi, and Keith Willoughby, *A robust optimization
model for green supplier selection and order allocation in a closed-loop supply chain considering
cap-and-trade mechanism*, `arXiv:2208.02926` (`main.tex`).

Below we record statement discrepancies and modeling clarifications between the literal displayed
formulas, prose definitions, and numerical benchmark tables in `main.tex`, together with compiling
Lean counterexamples satisfying all standing assumptions of the paper and amended/generalized
statements across [`SupplyChainCore.lean`](Papers/arxiv_2208_02926/SupplyChainCore.lean),
[`CarbonRegulation.lean`](Papers/arxiv_2208_02926/CarbonRegulation.lean),
[`CarbonMarketPenalty.lean`](Papers/arxiv_2208_02926/CarbonMarketPenalty.lean), and
[`Errata.lean`](Papers/arxiv_2208_02926/Errata.lean).

---

### 1. Truck-Category SOS2 Breakpoints and Double-Echelon Unit Sums (`Eqs. (27)–(32)`)

- **Source location**: `main.tex`, lines 446–452 (Eqs. (27)–(33)), compared against
  lines 273, 377, 469, 630–632 (Table 2, $K = 3$, $M_k = \{3000, 6000, 14000\}$), and
  lines 650–656 (Table 3).
- **Note**:
  1. Equations (28)–(32) index both the breakpoint weights $W_{jtkn}$ and the binary truck
     selectors $q_{jtkn} \in \{0, 1\}$ over $k \in \{1, \dots, K\}$ with $\sum_{k=1}^K q_{jtkn} = 1$,
     $\sum_{k=1}^K W_{jtkn} = 1$, $W_{jt1n} \le q_{jt1n}$,
     $W_{jt(k+1)n} \le q_{jt(k+1)n} + q_{jtkn}$ ($k = 1, \dots, K - 1$), and
     $W_{jtKn} \le q_{jt(K-1)n}$ (Eq. (30)). In standard Beale–Tomlin SOS2 interpolation, $K$
     segment binaries require $K + 1$ anchor weights (or $K$ anchors require $K - 1$ binaries).
     Under literal Eq. (30), choosing the largest truck category $q_{jtKn} = 1$ forces
     $q_{jtkn} = 0$ for all $k < K$ and hence $W_{jtkn} = 0$ for all $k \in \{1, \dots, K\}$,
     contradicting $\sum_{k=1}^K W_{jtkn} = 1$ for every $K \ge 2$.
  2. Equations (31)–(32) enforce $\sum_{k=1}^K q_{jtkn} = 1$ and $\sum_{k=1}^K W_{jtkn} = 1$
     simultaneously for both echelons $n \in \{1, 2\}$ and for every supplier-period pair $(j, t)$,
     without a zero load anchor $M_0 = 0$. Since $M_k \ge M_1 = 3000$ in Table 2, Eq. (27)
     ($\sum_i x_{ijt} = \sum_k M_k \sum_{n=1}^2 W_{jtkn}$) forces
     $\sum_i x_{ijt} \ge 2 M_1 = 6000$ for every $(j, t)$, which excludes unselected suppliers
     ($\sum_i X_{ijt} = 0$), small-truck orders ($\sum_i X_{i31} = 126$), and medium-truck orders
     ($\sum_i X_{i53} = 5999$) in Table 3, while the large-truck order $\sum_i X_{i12} = 8615$
     requires category $k = 3$.
- **Lean counterexamples**:
  - `Papers.arxiv_2208_02926.literalTruckOne_last_eq_zero` and
    `Papers.arxiv_2208_02926.not_isLiteralTruckOne_select_last`: for every $K = m + 2 \ge 2$,
    selecting the largest truck category is infeasible under literal Eqs. (28)–(33).
  - `Papers.arxiv_2208_02926.table2Params_literalTruck_order_ge_6000`,
    `Papers.arxiv_2208_02926.not_exists_isLiteralTruckFeasible_table3Orders`, and
    `Papers.arxiv_2208_02926.not_exists_isLiteralSupplyChainFeasible_table3Orders`: under the
    Table-2-interior benchmark `table2Params`, the reported Table 3 order matrix `table3Orders`
    admits no feasible literal truck assignment.
- **Formalized statement**: Prepending the zero load anchor $M_0 = 0$ (`anchoredBreakpoints` over
  $K + 1$ anchors and $K$ truck binaries) and allowing at most one active echelon/truck per
  $(j, t)$ (`IsAnchoredTruckSlot`, `IsAnchoredTruckFeasible`, equivalent via
  `isAnchoredTruckSlot_iff_zero_or_sos2` to either zero load or an active-echelon Beale–Tomlin
  `Optimization.IsSOS2Pair`) represents every supplier-period load in $[0, M_K]$
  (`exists_isAnchoredTruckSlot_iff_mem_Icc`) and realizes all twenty $(j, t)$ entries of
  `table3Orders` across inactive (`0`), Truck 1 (`126`), Truck 2 (`5999`), and Truck 3 (`8615`)
  regimes (`repaired_table3Orders_anchoredSupplyChainFeasible`).

---

### 2. Normalized Multi-Objective Deviation under Net Carbon Revenue (`Eq. (43)`)

- **Source location**: `main.tex`, lines 473–478 (Eq. (43)), compared against Eq. (15)
  (`main.tex:392`) and Table 5 (`main.tex:814, 816–817`).
- **Note**: Section 3.3 defines
  $$z_{\mathrm{total}} = \frac{z_1 - z_1^*}{z_1^*} + \frac{z_2 - z_2^*}{z_2^*} + \frac{z_3^* - z_3}{z_3^*}$$
  and states (line 477) that because $z_1 - z_1^* \ge 0$, $z_2 - z_2^* \ge 0$, and
  $z_3^* - z_3 \ge 0$, Eq. (43) remains nonnegative. In the cap-and-trade cost function $\xi_1^s$
  (Eq. (15)), revenue from selling unused carbon allowance is subtracted from operational cost.
  Even on bounded, strict no-arbitrage instances ($0 < BP_t^m < SP_t^{m'}$) strictly interior to
  every uniform parameter interval of Table 2, carbon-allowance revenue at the Step-1 cost optimum
  can exceed operational expenses so that $z_1^* < 0$. Whenever $z_1^* < 0$ and $z_1 > z_1^*$, the
  ratio $(z_1 - z_1^*) / z_1^*$ is strictly negative: $z_{\mathrm{total}}$ can become negative
  (as also seen numerically in Table 5, lines 814 and 816–817, where $z_{\mathrm{total}} = -0.306$
  and $-0.307$), and minimizing literal Eq. (43) places negative weight $1 / z_1^* < 0$ on $z_1$,
  strictly favoring higher-cost dominated solutions over lower-cost Pareto-dominating solutions.
- **Lean counterexamples**:
  - `Papers.arxiv_2208_02926.evalLiteralTotalObj_neg_and_dominated_on_netProfit` and
    `Papers.arxiv_2208_02926.evalLiteralTotalObj_reversal_forall_bounds`: on the
    Table-2-interior, cost-inflated, no-arbitrage benchmark `netProfitBenchmarkParams`, the
    allowance-selling feasible state `netProfitLowState` achieves $z_1 < 0$ and strictly
    Pareto-dominates the zero-sales state `netProfitHighState` ($z_1 > 0$, identical $z_2 > 0$ and
    $z_3 > 0$), yet literal `evalLiteralTotalObj` takes a strictly negative value at
    `netProfitHighState` while satisfying all three Step-1 bounds and uniquely minimizes at the
    Pareto-dominated higher-cost state.
- **Amended statements**:
  - Under explicit positivity $z_1^* > 0$, $z_2^* > 0$, $z_3^* > 0$, literal Eq. (43) is
    nonnegative and every Step-2 minimizer is Pareto efficient (`literalTotalObj_nonneg_of_pos`,
    `isEfficient_of_isMinOn_evalLiteralTotalObj`).
  - For arbitrary nonzero ideal values $z_1^* \ne 0$, $z_2^* \ne 0$, $z_3^* \ne 0$ (including
    net-profit cap-and-trade regimes $z_1^* < 0$), normalizing by $|z_k^*|$ (`absNormTotalObj`,
    `evalAbsNormTotalObj`) agrees identically with Eq. (43) when $z_1^*, z_2^*, z_3^* > 0$
    (`literalTotalObj_eq_absNormTotalObj_of_pos`), remains unconditionally nonnegative
    (`absNormTotalObj_nonneg`), and guarantees `Multiobjective.IsEfficient` Pareto optimality for
    every Step-2 minimizer (`isEfficient_of_isMinOn_evalAbsNormTotalObj`,
    `repaired_absNormTotalObj_netProfit`).

---

### 3. Cap-and-Trade Buy/Sell Variable Nomenclature vs. Model Equations (`Eqs. (15), (23)–(25)`)

- **Source location**: `main.tex`, lines 369–375 and 639, compared against Eq. (15) (line 392),
  Eq. (23) (lines 436–439), Eqs. (24)–(25) (lines 440–441), line 467, and Table 5
  (`main.tex:807–822`).
- **Note**: The decision-variable nomenclature list (lines 369–375) defines $\alpha_t$ as
  carbon allowance purchased, $\beta_t$ as carbon allowance sold, $\tau_t$ as the buying price, and
  $\phi_t$ as the selling price. In the mathematical equations, however, these roles are swapped:
  Eq. (15) writes $-\sum_t \alpha_t \tau_t + \sum_t \beta_t \phi_t$ (subtracting $\alpha_t \tau_t$
  from cost and adding $\beta_t \phi_t$), Eq. (23) writes
  $\text{Emissions}_{t,s} \le CAP_t - \alpha_t + \beta_t$ (decreasing available quota by $\alpha_t$
  and increasing it by $\beta_t$), and Eqs. (24)–(25) set $\tau_t = \max_m BP_t^m$ (highest buyer
  bid in the market, i.e., the manufacturer's selling price, as stated on line 467) and
  $\phi_t = \min_m SP_t^m$ (lowest seller ask, i.e., the manufacturer's buying price). Combining
  the lines 369–371 prose assignment ($\alpha_t \ge 0$ bought, $\beta_t = 0$ sold) with literal
  Eq. (23) makes it impossible to cover any period emission exceeding $CAP_t$.
- **Lean counterexamples**:
  - `Papers.arxiv_2208_02926.not_isCapFeasible_of_excess_emission_beta_zero` and
    `Papers.arxiv_2208_02926.not_isCapFeasible_excessCap_of_beta_zero`: on the Table-2-interior
    instance `excessCapBenchmarkParams` (`CEP = 0.011`, `CAP = 175`), `table3Orders` produces
    period-$1$ scenario-$2$ emissions $11416901 / 62500 > 175$, so no state with $\alpha_1 \ge 0$
    and $\beta_1 = 0$ can satisfy literal `IsCapFeasible`.
- **Formalized statement**: Interpreting $(\alpha_t, \tau_t)$ as allowance sold at maximum buyer bid
  and $(\beta_t, \phi_t)$ as allowance bought at minimum seller ask makes Eqs. (15), (23), (24),
  and (25) mutually consistent; symmetrically, keeping the lines 369–375 nomenclature corresponds
  to `IsSwappedCapFeasible` ($CAP_t + \alpha_t - \beta_t$), `IsSwappedPriceDetected`, and
  `swappedCostScenario` ($+\sum_t \alpha_t \tau_t - \sum_t \beta_t \phi_t$), and the involution
  `swapAnchoredCarbonRoles` establishes an exact feasibility- and objective-preserving bijection
  between the two formulations (`isSwappedAnchoredFeasible_iff_isAnchoredSupplyChainFeasible_swap`,
  `swappedTriObjVec_image_eq_triObjVec_image`,
  `repaired_excessCap_swapped_and_literal_equivalence`).

---

### 4. Parameter-Naming, Indexing, and Initial-Condition Alignments (`Eqs. (16)–(17), (26), (42)`)

- **Source location**: `main.tex`, lines 347–355, 404 (Eq. (16)), 414–415 (Eq. (17)), 443–444
  (Eq. (26)), 461 (Eq. (42)), and 585–624 (Table 2).
- **Note**:
  1. Eq. (17) prints `LC_{ijt}`, `ER_{ijt}`, `RE_{ijt}`, and `TS_{ijt}` for the qualitative green
     criteria, whereas Section 3.2 Parameters (`main.tex:349–355`) and Table 2 (`main.tex:610–624`)
     declare `EM_{ijt}`, `GP_{ijt}`, `RE_{ijt}`, and `PT_{ijt}`. `qualitativeGreenObj` in
     `SupplyChainCore.lean` uses the declared parameter names `(EM, GP, RE, PT)`.
  2. Table 2 (`main.tex:606`) prints `CER_{ijt}` whereas Section 3.2 Parameters (`main.tex:347`)
     and Eq. (16) (`main.tex:404`) use supplier-independent `CER_{it}`; `SupplyChainParams.CER`
     matches Eq. (16).
  3. Eq. (42) (`main.tex:461`) prints `\forall j, t, k` omitting echelon `n`, while Table 2
     (`main.tex:585–587`) specifies both echelons `n \in \{1, 2\}`; `IsCostInflated`
     (`TruckInflation.lean`) applies `(1 + ir)` uniformly across all `j, t, k, n`.
  4. Eq. (26) (`main.tex:443–444`) references `r_{i,t-1}` and `b_{i,t-1}` for `t = 1` without
     declaring initial inventory or backorder values (`r_{i,0}, b_{i,0}`). `IsInventoryBalanced`
     uses zero initial conditions `r_{i,0} = b_{i,0} = 0` (`prevPeriodVal`), and
     `IsInventoryBalancedWithInit` (`prevPeriodValInit` in `SupplyChainCore.lean`) generalizes
     Eq. (26) to arbitrary initial vectors `(r₀, b₀)` with `isInventoryBalancedWithInit_zero_iff`
     recovering `IsInventoryBalanced`.

---

### 5. Section 4 Analytical Comparative-Statics Modeling Clarifications (`Sections 4.3–4.5`)

- **Truck constraints across Sections 4.3–4.5**: Downstream comparative-statics theorems in
  `CarbonRegulation.lean` and `CarbonMarketPenalty.lean` are proved for the repaired zero-anchored
  SOS2 formulation (`IsAnchoredSupplyChainFeasible`) as well as for the truck-agnostic core
  constraints (`IsCoreConstraintFeasible`) and literal Eqs. (27)–(33)
  (`IsLiteralSupplyChainFeasible`).
- **Fixed Step-1 ideals in Step-2 cap and regime monotonicity**:
  `evalLiteralTotalObj_opt_antitone_cap`, `evalAbsNormTotalObj_opt_antitone_cap`,
  `evalLiteralTotalObj_opt_le_penalty`, and `evalAbsNormTotalObj_opt_le_penalty` hold the Step-1
  reference ideals `(z1Star, z2Star, z3Star)` fixed across `CAP` and policy-regime shifts;
  `exists_shifting_utopia_nonantitone` (`CarbonRegulation.lean`) exhibits a concrete two-point
  family showing that recomputing Step-1 utopia ideals separately at each cap level can cause the
  Step-2 normalized minimum to strictly decrease under a tighter cap.
- **Government excess-emission penalty rate in Section 4.5**: Section 4.5 (`main.tex:828–831`)
  compares cap-and-trade against a no-trading government penalty regime without introducing a
  separate parameter symbol for the unit excess-emission penalty rate, and states that the gap
  between the two regimes vanishes once the cap is lowered past 40% (`alpha = 0`).
  `IsPenaltyAnchoredFeasible` (`alpha = 0` inside `IsAnchoredSupplyChainFeasible`) implicitly sets
  this unit penalty rate to `minSellerPrice P t`. In addition, `CarbonMarketPenalty.lean`
  formalizes the explicit penalty-rate model (`govtPenaltyCostScenario`,
  `govtPenaltyRobustCostObj`, `IsGovtPenaltyAnchoredFeasible P pen`), proving cap-and-trade cost
  dominance `robustCostObj_opt_le_govtPenalty` whenever `minSellerPrice P t ≤ pen t`, exact
  equivalence with `IsPenaltyAnchoredFeasible` and `robustCostObj` when `pen = minSellerPrice P`
  (`isPenaltyAnchoredFeasible_iff_isGovtPenaltyAnchoredFeasible_minSellerPrice`,
  `govtPenaltyRobustCostObj_minSellerPrice_eq_robustCostObj`), and a strict
  cap-and-trade advantage whenever `minSellerPrice P t₀ < pen t₀` on positive excess emissions
  (`exists_strict_govtPenalty_gap_of_excess_gt`).

## Source & Attribution

- **Title**: *A robust optimization model for green supplier selection and order allocation in a closed-loop supply chain considering cap-and-trade mechanism*
- **Author(s)**: Hossein Mirzaee, Hamed Samarghandi, Keith Willoughby
- **Copyright**: Copyright © 2022 Hossein Mirzaee, Hamed Samarghandi, Keith Willoughby (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.02926 (`arXiv:2208.02926v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Formalized mathematical content**:
  - **Mulvey–Vanderbei–Zenios robust optimization & Yu–Li linearization (`Section 3.1`,
    Eqs. (1)–(14))**: Deterministic structural/control linear programs, finite-scenario recourse
    feasibility and universal slack completion, quadratic variance and $\ell_1$ mean-absolute-
    deviation solution robustness, convexity and Jensen comparison, and exact equivalence and
    uniqueness of the Yu–Li single-auxiliary absolute-deviation linearization (`yuLiOptTheta`).
  - **Closed-loop green supply chain & cap-and-trade formulation (`Section 3.2`,
    Eqs. (15)–(42))**: Full 29-parameter and 13-variable finite-dimensional model over `ℝ` (`I`
    products, `J` suppliers, `T` periods, `K` truck categories, `2` echelons, `S` scenarios, `M`
    carbon-market offers), 14-term scenario cost $\xi_1^s$, period and scenario carbon emissions
    $\xi_2^s$, qualitative green score $z_3$, robust objectives $z_1$ and $z_2$, cap-and-trade
    constraints, market bid/ask price detection, multi-period closed-loop inventory balance with
    Big-$M$ directional slack exactness and explicit initial-condition generalization
    (`IsInventoryBalancedWithInit`), literal and origin-anchored Beale–Tomlin SOS2 truck
    dispatch, and geometric `(1 + ir)^t` compound cost inflation across all nine cost-rate tables.
  - **Two-step multi-objective goal programming (`Section 3.3`, Eq. (43))**: Normalized deviation
    scalarization (`literalTotalObj` under positive ideal values and sign-safe `absNormTotalObj`
    for arbitrary nonzero ideal values), utopia-point characterization, and Pareto efficiency
    (`Multiobjective.IsEfficient`) of every Step-2 minimizer for `(z₁, z₂, -z₃)`.
  - **Analytical sensitivity & carbon-policy comparative statics (`Sections 4.1–4.5`,
    Tables 2–5)**: Monotone trade-offs in infeasibility penalty $\omega$ and deviation weights
    $\lambda_1, \lambda_2$ (including the Table 4 fixed-allocation affine law), feasible-set and
    optimal-cost monotonicity in `CAP` (for anchored, literal, and core feasibility), closed-form
    optimal period carbon trading and Coasean cap-shift operational/emission invariance, the
    `BP > SP` brokerage unboundedness vs. `BP < SP` strict complementary slackness dichotomy,
    manufacturer cost dominance and tight-cap equivalence between cap-and-trade and explicit-rate
    government-penalty regimes, multi-firm closed-market aggregate emission bounds, and concrete
    joint non-vacuity on `table2Params` and `table3Orders`.
  - **Statement discrepancies & clarifications (`## Formalization Notes`)**: Discrepancies and
    modeling alignments between literal displayed equations and prose/numerical specifications in
    `main.tex` are documented with compiling counterexamples satisfying all standing assumptions and
    amended/generalized theorems across `SupplyChainCore.lean`, `CarbonRegulation.lean`,
    `CarbonMarketPenalty.lean`, and `Errata.lean`.
- **Empirical content outside deterministic scope**: Sections 1–2 are narrative literature review
  with no formal statements, and the numerical solver outputs in Section 4 (Tables 3–5 and the
  plotted curves in Figures 2–5) depend on unpublished random draws from the uniform distributions
  $U(a, b)$ listed in Table 2. All underlying deterministic identities, structural properties, and
  comparative-statics claims are proved analytically in general form and instantiated on explicit
  rational benchmark parameters strictly interior to every Table 2 interval.

## Section-to-Module Mapping

| Source section (`main.tex`) | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 3.1, Eqs. (1)–(14) | [`RobustOptimization.lean`](Papers/arxiv_2208_02926/RobustOptimization.lean) | `detLinearObj`, `IsDetLinearFeasible`, `IsScenarioRobustFeasible`, `quadSolRobust`, `absSolRobust`, `linSolRobust`, `IsYuLiAux`, `yuLiOptTheta`, `generalRobustObj`, `linSolRobust_yuLiOptTheta`, `linSolRobust_eq_absSolRobust_iff`, `absSolRobust_eq_mean_add_two_downside`, `penalized_opt_mono`, `penalized_penalty_antitone` |
| Section 3.2, Eqs. (15)–(17), (23)–(26) | [`SupplyChainCore.lean`](Papers/arxiv_2208_02926/SupplyChainCore.lean) | `SupplyChainParams`, `DecisionState`, `AnchoredDecisionState`, `IsDecisionNonneg`, `costScenario`, `periodEmission`, `emissionScenario`, `qualitativeGreenObj`, `expectedInfeasibility`, `IsCapFeasible`, `swapCarbonRoles`, `maxBuyerPrice`, `minSellerPrice`, `IsPriceDetected`, `prevPeriodValInit`, `IsInventoryBalanced`, `IsInventoryBalancedWithInit`, `exists_tight_inventorySlack_of_directionalSplit` |
| Section 3.2, Eqs. (27)–(42) & Section 4 Tables 2–3 | [`TruckInflation.lean`](Papers/arxiv_2208_02926/TruckInflation.lean) | `IsLiteralTruckOne`, `IsLiteralTruckFeasible`, `anchoredBreakpoints`, `IsAnchoredTruckSlot`, `IsAnchoredTruckFeasible`, `isAnchoredTruckSlot_iff_zero_or_sos2`, `exists_isAnchoredTruckSlot_iff_mem_Icc`, `IsCostInflated`, `isCostInflated_iff_pow`, `operationalPeriodCost_inflated`, `table2Params`, `table3Orders`, `table3AnchoredTruckWitness` |
| Section 3.2 Eqs. (18)–(22), Section 3.3 Eq. (43), Sections 4.1–4.2 & Table 4 | [`RobustSupplyChain.lean`](Papers/arxiv_2208_02926/RobustSupplyChain.lean) | `robustCostObj`, `robustEmissionObj`, `IsCoreConstraintFeasible`, `IsLiteralSupplyChainFeasible`, `IsAnchoredSupplyChainFeasible`, `withYuLiTheta`, `triObjVec`, `literalTotalObj`, `absNormTotalObj`, `isEfficient_of_isMinOn_evalLiteralTotalObj`, `isEfficient_of_isMinOn_evalAbsNormTotalObj`, `expectedInfeasibility_antitone_omega_cost`, `linDeviation_cost_antitone_lam1`, `evalLiteralTotalObj_sub_lam2`, `table23_full_model_nonvacuous` |
| Section 4.3 | [`CarbonRegulation.lean`](Papers/arxiv_2208_02926/CarbonRegulation.lean) | `withCap`, `robustCostObj_opt_antitone_cap`, `robustCostObj_opt_antitone_cap_core`, `robustCostObj_opt_antitone_cap_literal`, `evalLiteralTotalObj_opt_antitone_cap`, `evalAbsNormTotalObj_opt_antitone_cap`, `exists_shifting_utopia_nonantitone`, `maxPeriodEmission`, `optCarbonAlpha`, `optCarbonBeta`, `withOptCarbonTrade`, `coasean_capShift_uniformPrice_invariance`, `coasean_capShift_uniformPrice_invariance_core`, `coasean_capShift_uniformPrice_invariance_literal`, `coasean_capShift_surplus_invariance`, `coasean_capShift_deficit_invariance` |
| Sections 4.4–4.5, Table 5 | [`CarbonMarketPenalty.lean`](Papers/arxiv_2208_02926/CarbonMarketPenalty.lean) | `addBrokerageVolume`, `exists_brokerage_unbounded`, `exists_brokerage_unbounded_core`, `exists_brokerage_unbounded_literal`, `noArbitrage_alpha_or_beta_eq_zero_of_isMinOn`, `withBP`, `withDetectedTau`, `robustCostObj_withBP_le`, `IsPenaltyAnchoredFeasible`, `IsPenaltyLiteralFeasible`, `IsGovtPenaltyAnchoredFeasible`, `robustCostObj_opt_le_penalty`, `evalAbsNormTotalObj_opt_le_penalty`, `robustCostObj_opt_le_govtPenalty`, `exists_strict_surplus_advantage`, `exists_strict_govtPenalty_gap_of_excess_gt`, `table23_capAndTrade_strict_advantage`, `penaltyFeasible_of_isMinOn_tightCap`, `closedMarket_sum_periodEmission_le_sum_cap`, `exists_penalty_aggregate_emission_gt_sum_cap` |
| Statement discrepancies & repairs | [`Errata.lean`](Papers/arxiv_2208_02926/Errata.lean) | `not_isLiteralTruckOne_select_last`, `not_exists_isLiteralSupplyChainFeasible_table3Orders`, `repaired_table3Orders_anchoredSupplyChainFeasible`, `evalLiteralTotalObj_neg_and_dominated_on_netProfit`, `repaired_absNormTotalObj_netProfit`, `not_isCapFeasible_excessCap_of_beta_zero`, `repaired_excessCap_swapped_and_literal_equivalence` |
