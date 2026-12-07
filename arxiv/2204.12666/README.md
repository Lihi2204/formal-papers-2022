# Transit Frequency Setting Problem with Demand Uncertainty (`arXiv:2204.12666v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All citations below refer to the compiled LaTeX source `main.tex` of *Transit Frequency Setting Problem with Demand Uncertainty* (`arXiv:2204.12666v2`).

### 1. Multiplier Placement in the Printed Robust Counterpart `(RC)` (`eq:robust_counterpart`)

- **Source location**: `main.tex`, lines 390–407 (`eq:robust_counterpart`, equations `(13c)–(13d)` and `(13g)`), `arXiv:2204.12666v2`.
- **Note**: Under Bertsimas–Sim budgeted uncertainty duality (`Lemma 1` with `\rho = 1` on `\{\zeta : \|\zeta\|_\infty \le 1, \|\zeta\|_1 \le \Gamma\}`), the budget parameter `\Gamma` multiplies the dual variable of the `\ell_1`-norm constraint in the inequality bound, whereas the dual feasibility constraints take the unscaled sum of the `\ell_\infty` and `\ell_1` dual variables:
  1. In printed `(13c)–(13d)` (lines 395–396), `\Gamma` is placed in front of `\nu^2`:
     $$\nu^{o,d,t,1} + \Gamma \nu^2 \geq M \sigma_t^{o,d}, \qquad \nu^{o,d,t,1} + \Gamma \nu^2 \geq -M \sigma_t^{o,d}$$
     instead of `\nu^{o,d,t,1} + \nu^2 \geq \pm M \sigma_t^{o,d}` (since `\Gamma` already multiplies `\nu^2` in `(13b)`).
  2. In printed `(13g)` (line 399), `\Gamma` is omitted in front of `\nu^{o,d,t,4}`:
     $$\sum_{(o',d',t') \in \mathcal{F}} \nu_{o',d',t'}^{o,d,t,3} + \nu^{o,d,t,4} \leq \mu_t^{o,d} - \sum_{v, p, \tau} \lambda_{t,\tau}^{o,d,p,v}$$
     instead of `\sum_{(o',d',t') \in \mathcal{F}} \nu_{o',d',t'}^{o,d,t,3} + \Gamma \nu^{o,d,t,4} \leq \dots`.
- **Compiling Lean counterexamples** (in [`Papers/arxiv-2204.12666/RobustCounterpart.lean`](Papers/arxiv_2204_12666/RobustCounterpart.lean) on the physical transit network `errataDemoTransitLine`, verified by `errataDemoTransitLine_isPhysical`):
  - `Papers.arxiv_2204_12666.TransitLine.printedRC_looser_than_adaptiveRobust_of_gt_one`: for `\Gamma = 2`, `\mu = 5`, `\sigma = 1`, `M = 10`, printed `(RC)` admits `(x = 0, \lambda = 0, \alpha = 110)` (via `\nu^2 = 5`), giving `printedRobustCounterpartOptVal ≤ 110`, whereas `(RO')` is infeasible at `\alpha = 110` and satisfies `120 ≤ adaptiveRobustOptVal`.
  - `Papers.arxiv_2204_12666.TransitLine.printedRC_infeasible_at_zero_budget_counterexample`: for `\Gamma = 0`, `\mu = 1/2`, `\sigma = 1`, `(RO')` is feasible whereas printed `(RC)` has an empty feasible set because printed `(13g)` requires `\nu^3 + \nu^4 \leq 1/2` while `(13h)` requires `\nu^3 + \nu^4 \geq 1`.
- **Amended formalization**: `Papers.arxiv_2204_12666.TransitLine.IsRepairedRobustCounterpartFeasible`, `adaptiveRobustFeasible_iff_repairedRobustCounterpart`, and `adaptiveRobustOptVal_eq_repairedRobustCounterpartOptVal` prove exact equivalence with `(RO')` for all `\Gamma \geq 0`.

### 2. Omitted Decision Vector `\boldsymbol{x}` in Printed Lemma 1 (`lemma:budget_RC`)

- **Source location**: `main.tex`, lines 379–384 (`lemma:budget_RC`), `arXiv:2204.12666v2`.
- **Note**: The second displayed inequality of Lemma 1 (line 383, citing Bertsimas et al., 2020) prints
  $$\Bar{\boldsymbol{a}}^T + \rho \norm{\boldsymbol{y}}_1 + \Gamma \norm{\boldsymbol{P}^T \boldsymbol{x} - \boldsymbol{y}}_{\infty} \leq b,$$
  omitting the decision vector `\boldsymbol{x}` in the leading scalar inner product `\Bar{\boldsymbol{a}}^T \boldsymbol{x}` (and leaving `\Bar{\boldsymbol{a}}^T` as a row vector when the ambient dimension exceeds `1`).
- **Compiling Lean counterexample**: `Papers.arxiv_2204_12666.TransitLine.lemma1_missing_x_counterexample` (`n = Fin 1`, `\iota = Fin 1`, `\bar{a} = (1)`, `P = 0`, `\rho = 1`, `\Gamma = 1`, `x = (0)`, `b = 0`), where `(\bar{a} + P z)^T x = 0 \leq 0` holds for all `z` in the uncertainty set, whereas `\bar{a}_0 + \rho \|y\|_1 + \Gamma \|P^T x - y\|_\infty \geq 1 > 0` fails for every `y`.
- **Amended formalization**: `Papers.arxiv_2204_12666.TransitLine.lemma1_budget_rc` (proved from `PaperLib.Optimization.forall_symmBudget_matrix_le_iff`).

### 3. Non-Adaptive `(RO)` vs. Adaptive `(RO')` Citation in Section 3.5

- **Source location**: `main.tex`, lines 443–492 (`lemma:unit_loss_bound` and `prop:finite_loss_bound`), `arXiv:2204.12666v2`.
- **Note**: Line 443 defines `Z^*(\mathcal{F})` as the optimal objective value of the non-adaptive formulation `(RO)` (`eq:robust_model`) rather than the adaptive reformulation `(RO')` (`eq:robust_model_2`). As observed earlier in Section 3.4 (line 354), `(RO)` imposes a static slack vector `\eta_t^{o,d}` across all `\boldsymbol{\zeta} \in \mathcal{U}(\Gamma)` via equality `(10b)`, so `(RO)` has an empty feasible set whenever `\Gamma > 0` and at least one flow has `\sigma_t^{o,d} \neq 0`.
- **Compiling Lean theorem**: `Papers.arxiv_2204_12666.TransitLine.nonAdaptiveRobust_infeasible_of_pos` proves that `(RO)` is infeasible whenever `0 < \Gamma` and some flow `f_0 \in F` has `\sigma(f_0) \neq 0` (leaving `Z_{RO}^*(F) = +\infty` in extended-real convention, or `0` under Lean's totalized real `sInf ∅`).
- **Amended formalization**: `Papers.arxiv_2204_12666.TransitLine.adaptiveRobustOptVal_sub_le_sharp`, `unit_loss_bound`, and `finite_loss_bound` establish the sharper (`M \ell`), unit-loss (`2 M \ell`), and finite-loss (`2 M \ell f(\epsilon)`) bounds for the adaptive objective `adaptiveRobustOptVal` (`Z_{RO'}^*`) of `(RO')`.

## Source & Attribution

- **Title**: *Transit Frequency Setting Problem with Demand Uncertainty*
- **Author(s)**: Xiaotong Guo, Baichuan Mo, Haris N. Koutsopoulos, Shenhao Wang, Jinhua Zhao
- **Copyright**: Copyright © 2022 Xiaotong Guo, Baichuan Mo, Haris N. Koutsopoulos, Shenhao Wang, Jinhua Zhao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.12666 (`arXiv:2204.12666v2`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete Lean 4 formalization of *Transit Frequency Setting Problem with Demand Uncertainty* (`arXiv:2204.12666v2`, compiled from `main.tex` and `appendix.tex`, excluding `%`-commented draft material), proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

- **Formalized mathematical content**:
  - **Section 3.1**: Single-line transit network parameters, pattern-stop incidence (`\mathcal{P}^{o,d}`, `\mathcal{S}_p^{\mathrm{before}}(s)`, `\mathcal{S}_p^{\mathrm{after}}(s)`), eligible boarding windows, feasible dispatch schedule set `\mathcal{X}_B` (`eq:feasible_x`) with pattern sparsity (`eq:sparsity`), vehicle load (`eq:load_function`), flow conservation (`eq:flow_conservation`), and the nominal TFSP model `(P)` (`eq:basic_ILP`).
  - **Section 3.2**: Crowding-extended TFSP model `(P-C)` (`eq:crowding_ILP`), including guaranteed feasibility under nonnegative demand and exact reduction to `(P)` when `\omega = 0`.
  - **Section 3.3**: Two-stage stochastic TFSP model `(SP)` (`eq:ILP_SP`) across scenario demand matrices.
  - **Section 3.4**: Bertsimas–Sim budgeted uncertainty set `\mathcal{U}(\Gamma)` (`eq:budget_set`), proof that the non-adaptive formulation `(RO)` (`eq:robust_model`) is infeasible whenever `\Gamma > 0` and at least one flow has `\sigma_t^{o,d} \neq 0`, the adaptive reformulation `(RO')` (`eq:robust_model_2`), `Lemma 1` (`lemma:budget_RC`), and exact MILP equivalence with the repaired deterministic robust counterpart `(RC)` (`eq:robust_counterpart`).
  - **Section 3.5**: Sparsity reduction (`Proposition 1`, `prop:sparsity`) across `(P)`, `(P-C)`, `(SP)`, and `(RO')`; heuristic Transit Downsizing `\tilde{\mathcal{F}}(\epsilon)` and dimensionality reduction function `f(\epsilon)` with all stated monotonicity, boundary, and asymptotic limit properties; sharper (`M \ell`) and paper (`2 M \ell`) unit-loss bounds (`Lemma 2`, `lemma:unit_loss_bound`); and the finite-loss bound `\Lambda(\epsilon) = 2 M \ell f(\epsilon)` (`Proposition 2`, `prop:finite_loss_bound`).
  - **Section 4.1**: Concrete instantiation of the Chicago Transit Authority (CTA) Western Avenue corridor (local Route 49 with 82 stops and express Route X49 with 35 stops across 24 five-minute intervals, standard and articulated buses from `Table 1`) and a joint intended-domain non-vacuity theorem verifying simultaneous satisfiability of all main theorem hypotheses on this corridor.
- **Empirical experiments**: Sections 4.2–4.3 report numerical Gurobi 9.0.3 solver runs, synthetic Poisson demand simulations, `Table 2` solver optimality-gap records, and empirical schedule plots (`Figures 1–10` and `Appendix A`), which are empirical computational benchmarks rather than mathematical theorems.
- **Statement discrepancies**: Mathematical discrepancies in printed `Lemma 1`, printed `(RC)`, and `Section 3.5` are documented with compiling Lean counterexamples and amended theorems in `## Formalization Notes`.

## Module Architecture

| File | Coverage |
|:--- |:--- |
| [`Papers/arxiv-2204.12666.lean`](Papers/arxiv_2204_12666/) | Umbrella module exporting all formalization modules |
| [`Network.lean`](Papers/arxiv_2204_12666/Network.lean) | `PassengerFlow`, `TransitLine`, `IsPhysical`, stop incidence, boarding windows, `IsFeasibleSchedule` (`\mathcal{X}_B`) |
| [`NominalAndStochastic.lean`](Papers/arxiv_2204_12666/NominalAndStochastic.lean) | `vehicleLoad`, `servedFlow`, `(P)`, `(P-C)`, `(SP)`, and `Proposition 1` (`prop:sparsity`) |
| [`RobustCounterpart.lean`](Papers/arxiv_2204_12666/RobustCounterpart.lean) | `\mathcal{U}(\Gamma)`, `(RO)` infeasibility, `(RO')`, `Lemma 1`, repaired `(RC)` equivalence, and formalization notes counterexamples |
| [`TransitDownsizing.lean`](Papers/arxiv_2204_12666/TransitDownsizing.lean) | Adaptive `Proposition 1`, `\tilde{\mathcal{F}}(\epsilon)`, `f(\epsilon)`, `Lemma 2`, `Proposition 2`, CTA Route 49 / X49 (`ctaRoute49X49`), and joint non-vacuity |

Reusable duality theory for symmetric `\ell_\infty`/`\ell_1` budgeted uncertainty polytopes is developed in [`PaperLib/Optimization/Robust/BudgetedUncertainty/Symmetric.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/Robust/BudgetedUncertainty/Symmetric.lean).
