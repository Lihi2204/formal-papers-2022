# Pricing and Remunerating Electricity Storage Flexibility Using Virtual Links

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Weiqi Zhang, Philip A. Tominac, and Victor M. Zavala,
*Pricing and Remunerating Electricity Storage Flexibility Using Virtual Links*
(`arXiv:2204.07281v3`).

All theorems in this formalization are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- [`Defs.lean`](Papers/arxiv_2204_07281/Defs.lean): Section 2 and Sections 3.1–3.2:
  - Physical ESR parameters (`ESRParams`, `ESRParams.WellPosed`), round-trip efficiency
    `ESRParams.roundTripEff` ($\eta_b = \eta^c_b \eta^d_b$), net-charging efficiency
    `ESRParams.netChargeEff` ($\eta^c_b / \eta^d_b$), and net SOC bounds
    `ESRParams.deltaSUb`, `ESRParams.deltaSLb`.
  - State-of-charge trajectory `socTrajectory` `(2.1a)` and aggregated net SOC change
    `netSOCChange` `(2.2)` (`socTrajectory_eq_s0_add_netSOCChange`).
  - Full operational model `IsFeasibleESRWithSOC` `(2.1)` and SOC-eliminated operational model
    `IsFeasibleESR` `(2.3)` with exact equivalence `exists_soc_isFeasibleESRWithSOC_iff`.
  - Directed transmission line decomposition `DirectedEdge` ($l^+, l^-$), space-time electricity
    market `SpaceTimeMarket`, DC power flow `(3.4)`–`(3.5)`, base clearing problem `(3.6)`–`(3.7)`
    (`IsFeasibleBaseMarket`, `IsOptimalBaseMarket`), and participant profit identities `(3.8)`
    (`supplierProfit`, `consumerProfit`, `lineProfit`, `neg_baseMarketObj_eq_sum_profits`).
  - ESR market data `ESRMarket`, allocation `ESRAllocation`, objective `esrMarketObj`, and
    robust ESR feasibility/optimality (`IsFeasibleRobustESR`, `IsOptimalRobustESR`).
- [`BaseESRMarket.lean`](Papers/arxiv_2204_07281/BaseESRMarket.lean): Section 3.3 and Appendix A proof of Theorem 1:
  - Base ESR market clearing problem `(3.9)` (`IsFeasibleBaseESR`, `IsOptimalBaseESR`), partial
    Lagrangian `baseESRLagrangian` `(3.10)` (`baseESRLagrangian_eq_neg_sum_profits`), and
    Lagrangian dual objective `baseESRDualObj` `(3.11)`.
  - Strong LP partial-Lagrangian saddle-point existence
    `exists_piStar_isLagrangianSaddleBaseESR_of_isOptimalBaseESR` (via Farkas' lemma) and
    primal-dual decomposition into individual ESR profit maximization `(3.12)`
    (`IsOptimalESRProfitMax`, `IsLagrangianSaddleBaseESR.isOptimalESRProfitMax`).
  - **Theorem 1**:
    `baseESR_complementarity_of_strict` (complementarity $p^{c*}_{b,t} p^{d*}_{b,t} = 0$ under
    strict price threshold `(3.13)` when $\eta_b < 1$), `baseESR_complementarity_of_nonneg_prices`
    (complementarity for all $\pi^*_{b,t} \ge 0$ when $\eta_b < 1$ and
    $\eta_b \alpha^{sd}_{b,t} + \alpha^{sc}_{b,t} > 0$), and `baseESR_complementarity_ideal`
    (existence of complementary optimal schedules for ideal ESRs $\eta_b = 1$).
- [`RobustESRMarket.lean`](Papers/arxiv_2204_07281/RobustESRMarket.lean): Section 3.4 and Appendix A proof of Theorem 2:
  - Conservative SOC upper-bound function `robustSOCUpper` `(3.14)` and bound inequality
    `netSOCChange_le_robustSOCUpper`.
  - Robust ESR market `(3.15)` (`IsFeasibleRobustESR`, `IsOptimalRobustESR`), exact energy
    upper-bound implication `IsFeasibleRobustESR.energy_upper_exact`, feasible-set inclusion
    `IsFeasibleRobustESR.isFeasibleESR` (`Robust ⊆ Base`), and welfare comparison
    `esrMarketObj_le_of_isFeasibleRobustESR`.
  - Robust partial-Lagrangian saddle-point existence
    `exists_piStar_isLagrangianSaddleRobustESR_of_isOptimalRobustESR` and robust ESR profit
    maximization `(3.16)` (`IsOptimalRobustESRProfitMax`).
  - **Theorem 2**: `robustESR_complementarity`
    (every optimal solution of `(3.15)` satisfies $p^{c*}_{b,t} p^{d*}_{b,t} = 0$ whenever
    $\alpha^{sc}_{b,t} + \alpha^{sd}_{b,t} > 0$), `exists_isOptimalRobustESR_compl` (existence
    of an optimal complementary solution whenever $\alpha^{sc}_{b,t} + \alpha^{sd}_{b,t} \ge 0$),
    and `counterexample_robust_complementarity_zero_bid` (non-uniqueness when
    $\alpha^{sc}_{b,t} + \alpha^{sd}_{b,t} = 0$).
- [`VirtualLinkMarket.lean`](Papers/arxiv_2204_07281/VirtualLinkMarket.lean): Section 3.5 and Appendix A proof of Theorem 3:
  - Virtual link family `VirtualLink`, space-time and ESR partitions (`vlInNode`, `vlOutNode`,
    `vlInESR`, `vlOutESR`), completeness `IsCompleteVirtualLinks`, operations mapping `(3.17)`
    (`inducedCharge`, `inducedDischarge`), and nodal aggregation `(3.18)`
    (`sum_esrsAt_inducedCharge_eq`, `sum_esrsAt_inducedDischarge_eq`).
  - Virtual link clearing formulations `(3.19)` (`IsFeasibleVLMarket` and corrected robust
    bound `IsFeasibleVLMarketRobust`, `IsOptimalVLMarketRobust`) and objective equivalence
    `esrMarketObj_induced_eq_vlMarketObjFull`.
  - **Theorem 3**: `vl_market_equivalence` (bi-directional
    equivalence of `(3.19)` and `(3.15)` under complete virtual links, $\eta^c_b, \eta^d_b > 0$,
    and equivalent bid prices $\alpha^\delta_v = \alpha^{sc}_{b(v), t_c(v)} +
    \eta_{b(v)} \alpha^{sd}_{b(v), t_d(v)}$), together with boundary counterexamples
    `counterexample_vl_noncompl_one_step` and `counterexample_vl_soc_ub_coeff`.
  - ESR remuneration `(3.20)` (`vlESRRemuneration_eq`), individual virtual-link ESR profit
    maximization `(3.21)` (`IsOptimalVLESRProfitMax`), activation price spread `(3.22)`
    (`vl_marginal_profit_nonneg_iff`), and round-trip efficiency derivative `(3.23)`
    (`hasDerivAt_minProfitablePriceDiff`).
- [`CaseStudy.lean`](Papers/arxiv_2204_07281/CaseStudy.lean): Section 4.1 (`3-time, single-node system`) and boundary
  counterexamples:
  - Single-node 3-period test market `singleNodeMarket` with generator ramping `(4.24)`
    (`SatisfiesGeneratorRamping`), ramp-constrained optimality/saddle predicates, and complete
    virtual link family `SingleNodeVL`.
  - Scenario 3 verification (at nominal ESR bids $\alpha^{sc} = \alpha^{sd} = 0.1$):
    `scenario3_baseESR_noncompl_witness` (base market `(3.9)` with ramping `(4.24)` is optimal
    at `scenario3BaseAlloc` and dual prices $\pi^* = [-35, 60, 10]$, reaches $s_1 = 100$ with
    simultaneous charge/discharge $p^c_0 p^d_0 > 0$, and achieves social welfare
    $956819/258 \approx 3708.60$) and `scenario3_robustESR_optimal_witness` /
    `scenario3_vl_lift_exists` (robust and virtual-link formulations are optimal at
    `scenario3RobustAlloc` and $\pi^* = [-35, 60, 10]$, enforce $p^c_t p^d_t = 0$, cap
    $s_1 = 99$, and achieve social welfare $65407/18 \approx 3633.72$).
  - Scenario 4 verification: `scenario4_compl_below_threshold` (certifies primal optimality and
    dual-price saddle optimality with $\pi_0 = -24.9$ under `(4.24)`, showing complementarity
    holds despite $\pi_0 = -24.9$ lying strictly below the `(3.13)` threshold).
  - Exact boundary counterexample `counterexample_theorem1_nonstrict_threshold` showing that
    strict inequality in `(3.13)` is required when $\eta_b < 1$.

## Scope Notes

- All mathematical definitions, equations, Theorems 1–3, and the analytical single-node case
  study results (Section 4.1) are formalized with complete proofs under standard Lean axioms.
- Section 4.2 (`30-node system with one ESR`) consists of numerical simulation figures on the
  IEEE 30-bus PGLib-OPF test case without theorem or lemma statements, and is outside the scope
  of theorem formalization.
- See `## Formalization Notes` for minor typographical and boundary-condition discrepancies in
  `arXiv:2204.07281v3` resolved in the formalization.

## Formalization Notes

The notes below record mathematical and typographical discrepancies identified in
Weiqi Zhang, Philip A. Tominac, and Victor M. Zavala, *Pricing and Remunerating Electricity
Storage Flexibility Using Virtual Links* (`arXiv:2204.07281v3`, `main_v4.tex`) during
formalization. Equation numbers follow the compiled `main_v4.tex` numbering (where the equation
counter does not reset across sections).

1. **Line profit formula `(3.8c)` (`main_v4.tex:196`) and partial Lagrangian `(3.10)` (`main_v4.tex:229`)**:
   - In `(3.8c)`, line profit is printed as
     $\phi^f_{k,t} := (\pi_{\mathrm{rec}(l),t} - \pi_{\mathrm{snd}(l),t} - \alpha^f_k) f_k$,
     which has the correct nodal price difference sign $(\pi_{\mathrm{rec}(k),t} - \pi_{\mathrm{snd}(k),t} - \alpha^f_{k,t}) f_{k,t}$
     consistent with the nodal power balance `(3.6b)` / `(3.9b)`, but indexes $\pi$ by the
     undirected line $l$ rather than directed edge $k$ and omits the time index $t$ on
     $\alpha^f_{k,t}$ and $f_{k,t}$.
   - In the expanded form of the partial Lagrangian `(3.10)` (`main_v4.tex:229`), collecting the
     $f_{k,t}$ terms from the objective and nodal balance yields
     $-(\pi_{\mathrm{rec}(k),t} - \pi_{\mathrm{snd}(k),t} - \alpha^f_{k,t}) f_{k,t} = -\phi^f_{k,t}$,
     whereas `(3.10)` prints $+(\pi_{\mathrm{rec}(k)} + \pi_{\mathrm{snd}(k)} + \alpha^f_{k,t}) f_{k,t}$
     inside the negated sum (with sign errors on $\pi_{\mathrm{snd}(k),t}$ and $\alpha^f_{k,t}$,
     and omitted time indices on $\pi$).
   - Formalized with the exact sign-consistent identities in `Defs.lineProfit`,
     `Defs.neg_baseMarketObj_eq_sum_profits`, and `BaseESRMarket.baseESRLagrangian_eq_neg_sum_profits`.

2. **Non-strict inequality at the Theorem 1 price threshold `(3.13)` (`main_v4.tex:264`)**:
   - Theorem 1 states that $p^{c*}_{b,t} p^{d*}_{b,t} = 0$ holds whenever
     $\pi^*_{b,t} \ge -\frac{1}{1-\eta_b}(\eta_b \alpha^{sd}_{b,t} + \alpha^{sc}_{b,t})$
     (assuming $\eta_b < 1$). In the Appendix proof (`main_v4.tex:607`), exact equality in `(3.13)`
     makes the objective difference between $(p^c_b - \epsilon, p^d_b - \eta_b \epsilon)$ and
     $(p^c_b, p^d_b)$ identically $0$, so simultaneous charging and discharging can remain optimal.
   - `CaseStudy.counterexample_theorem1_nonstrict_threshold` constructs an explicit optimal schedule
     for `(3.12)` with $T = 1$, $\eta^c = 1/2$, $\eta^d = 1$ ($\eta = 1/2 < 1$), $\alpha^{sc}_0 = 1$,
     $\alpha^{sd}_0 = 2$, and $\pi_0 = -4 = -\frac{1}{1-\eta}(\eta \alpha^{sd}_0 + \alpha^{sc}_0)$
     satisfying $p^{c*}_0 = 2 > 0$ and $p^{d*}_0 = 1 > 0$. Replacing `≥` by `>` in `(3.13)` restores
     uniqueness of complementarity (`BaseESRMarket.baseESR_complementarity_of_strict`), while under
     `≥` an optimal complementary solution still exists (`BaseESRMarket.exists_optimalESRProfitMax_compl_of_ge`).

3. **Direction of feasible-set inclusion between `(3.9)` and `(3.15)` (`main_v4.tex:293`)**:
   - Following `(3.15)`, the prose states that inequality `(3.14)` *"implies that the feasible
     region of `(3.9)` is a subset of the feasible region of `(3.15)`."* Because `(3.14)` upper-bounds
     the exact net SOC change by the robust upper-bound function, imposing `(3.15e)` is more
     restrictive than `(3.9d)`: the feasible region of `(3.15)` is a subset of the feasible region
     of `(3.9)` (and the optimal cost of `(3.15)` is greater than or equal to that of `(3.9)`).
   - Proved in `RobustESRMarket.IsFeasibleRobustESR.isFeasibleESR` and
     `RobustESRMarket.esrMarketObj_le_of_isFeasibleRobustESR`.

4. **Zero-bid boundary case in Theorem 2 (`main_v4.tex:310`)**:
   - Theorem 2 states unconditionally that every optimal solution of `(3.15)` satisfies
     $p^{c*}_{b,t} p^{d*}_{b,t} = 0$. In the Appendix proof (`main_v4.tex:625`), the objective
     improvement from eliminating simultaneous charging and discharging is
     $\sum_{t \in \mathcal{T}} (\alpha^{sd}_{b,t} + \alpha^{sc}_{b,t}) \epsilon_t$,
     which vanishes when $\alpha^{sc}_{b,t} + \alpha^{sd}_{b,t} = 0$.
   - `RobustESRMarket.counterexample_robust_complementarity_zero_bid` exhibits an optimal solution
     of `(3.16)` with $T = 1$, $\eta^c = 1/2$, $\eta^d = 1$, $\alpha^{sc}_0 = \alpha^{sd}_0 = 0$,
     and $\pi_0 = 0$ having $p^{c*}_0 = 1$ and $p^{d*}_0 = 1/2$. Requiring
     $\alpha^{sc}_{b,t} + \alpha^{sd}_{b,t} > 0$ ensures $p^{c*}_{b,t} p^{d*}_{b,t} = 0$ for every
     optimal solution (`RobustESRMarket.robustESR_complementarity`), while for
     $\alpha^{sc}_{b,t} + \alpha^{sd}_{b,t} \ge 0$ an optimal complementary solution always exists
     (`RobustESRMarket.exists_isOptimalRobustESR_compl`).

5. **Objective, SOC upper-bound coefficients, and nonnegativity constraints in virtual link formulations `(3.19)` and `(3.21)` (`main_v4.tex:338, 363, 368, 370, 409`)**:
   - In `(3.19a)` (`main_v4.tex:363`), the printed objective omits the net-charging and
     net-discharging bid cost terms
     $\sum_{t \in \mathcal{T}} \sum_{b \in \mathcal{B}} (\alpha^{sc}_{b,t} p^{nc}_{b,t} + \alpha^{sd}_{b,t} p^{nd}_{b,t})$,
     which appear in the Appendix derivation of Theorem 3 and in the individual virtual-link ESR
     profit maximization objective `(3.21a)`. Including these terms yields
     `VirtualLinkMarket.vlMarketObjFull`, which equals `esrMarketObj` under the operations mapping
     `(3.17)` (`VirtualLinkMarket.esrMarketObj_induced_eq_vlMarketObjFull`).
   - Substituting the operations mapping `(3.17)` into the robust SOC upper bound `(3.15e)` gives
     $$\frac{\eta^c_b}{\eta^d_b} \sum_{t'=1}^t \left[ \sum_{v \in \mathcal{V}^{\mathrm{out}}_{b,t'}} \delta_v - \sum_{v \in \mathcal{V}^{\mathrm{in}}_{b,t'}} \eta_b \delta_v \right] \le \Delta\bar{s}_b - \frac{\eta^c_b}{\eta^d_b} \sum_{t'=1}^t (p^{nc}_{b,t'} - p^{nd}_{b,t'}),$$
     whereas both `(3.19e)` (`main_v4.tex:368`) and `(3.21c)` (`main_v4.tex:409`) print
     $\Delta\bar{s}_b - \eta^c_b \sum_{t'=1}^t p^{nc}_{b,t'}$ (missing the $1/\eta^d_b$ factor on
     $p^{nc}_{b,t'}$ and omitting $+\frac{\eta^c_b}{\eta^d_b}\sum_{t'=1}^t p^{nd}_{b,t'}$).
     `VirtualLinkMarket.counterexample_vl_soc_ub_coeff` shows that the literal `(3.19e)` bound
     differs from `(3.15e)` under `(3.17)` whenever $\eta^c_b > 0$, $\eta^d_b \ne 1$, and
     $p^{nc}_{b,t} > 0$. `VirtualLinkMarket.IsFeasibleVLMarketRobust` and
     `VirtualLinkMarket.IsFeasibleVLESRProfitMax` both use the corrected coefficient
     $\frac{\eta^c_b}{\eta^d_b}$ on $\sum_{t'=1}^t p^{nc}_{b,t'}$.
   - Additionally, `main_v4.tex:338` prints $p^{nc}_{b,t} \in \mathbb{R}_+, p^{nc}_{b,t} \in \mathbb{R}_+$
     (repeating $p^{nc}_{b,t}$ instead of $p^{nd}_{b,t}$), and `(3.19g)` (`main_v4.tex:370`) writes
     $\delta \ge 0$ without explicitly listing $p^{nc}, p^{nd} \ge 0$.

6. **Implicit completeness and complementarity hypotheses in Theorem 3 (`main_v4.tex:375–378`)**:
   - Theorem 3 asserts equivalence between `(3.19)` and `(3.15)` whenever
     $\alpha^\delta_v = \alpha^{sc}_{b(v),t_c(v)} + \eta_{b(v)} \alpha^{sd}_{b(v),t_d(v)}$.
     For $T = 1$ (where $\mathcal{V} = \emptyset$), a non-complementary feasible allocation
     $p^c_{b,0} = p^d_{b,0} = 1$ of `(3.15)` cannot be lifted to any feasible allocation of `(3.19)`
     because `(3.19d)` forces $p^{nd}_{b,0} = 0$ when $\Delta\underline{s}_{b,0} = 0$
     (`VirtualLinkMarket.counterexample_vl_noncompl_one_step`).
   - Assuming a complete virtual link family (`IsCompleteVirtualLinks`), positive efficiencies
     $\eta^c_b, \eta^d_b > 0$, and $\alpha^{sc}_{b,t} + \alpha^{sd}_{b,t} > 0$, Theorem 3 holds
     in full (`VirtualLinkMarket.vl_market_equivalence`).

## Source & Attribution

- **Title**: *Pricing and Remunerating Electricity Storage Flexibility Using Virtual Links*
- **Authors**: Weiqi Zhang, Philip A. Tominac, Victor M. Zavala
- **Source**: `arXiv:2204.07281v3` (<https://arxiv.org/abs/2204.07281>)
- **Copyright**: Copyright © 2022 Weiqi Zhang, Philip A. Tominac, and Victor M. Zavala
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Warranty Disclaimer**: As provided under Section 5 of `CC BY 4.0`, the original work and
  this adaptation are provided as-is without warranties of any kind.
- **Adaptation Notice**: This Lean 4 formalization and accompanying documentation are an
  AI-generated adaptation of the mathematical definitions, theorems, and proofs in
  `arXiv:2204.07281v3`. No endorsement by the original authors is implied.
