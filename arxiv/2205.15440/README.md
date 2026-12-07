# Lithium-Ion Battery Charging Schedule Optimization to Balance Battery Usage and Degradation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical models, Gaussian process price forecasting theory, constrained multi-objective optimization methods, and analytical schedule characterizations from `arXiv:2205.15440`.

## Formalization Notes

- In Subsection "Battery Degradation Model" (`Write_Up.tex`, lines 110 and 135), the update $SOC_t = SOC_{t-1} + \frac{P_t^b \Delta T}{V_{\mathrm{nom}} I_{1C}}$ adds the dimensionless energy ratio $\frac{P_t^b \Delta T}{V_{\mathrm{nom}} I_{1C}}$ directly while constraining $0 \le SOC_t \le 100$; `socStep` and `IsSocFeasible` preserve both compiled equations verbatim without rescaling constants.
- In Subsection "Cost Model Prediction" (`Write_Up.tex`, line 213), the conditional sample-mean denominator $\sum_{j = i - m}^i \mathbf{1}[h_k = h_j]$ is positive whenever the historical window contains at least one matching hour-of-day observation (for example, any window spanning $\ge 24$ consecutive hours such as the $3$-day window in Section "Results"); `hourlyPriorMean` guards this division explicitly via `hourlyPriorMean_nonempty_card_pos`.

The notes below record two statement discrepancies in the compiled LaTeX source of Jacob Azoulay and Nico Carballal, *Lithium-Ion Battery Charging Schedule Optimization to Balance Battery Usage and Degradation*, `arXiv:2205.15440` (`arXiv:2205.15440v1`, submitted 2022-05-30; `Write_Up.tex`), together with their compiling Lean 4 counterexamples and amended formulations inside `namespace Papers.arxiv_2205_15440`.

---

### 1. Subsection "Battery Degradation Model" (`Write_Up.tex`, lines 154–164): Piecewise Guard and Affine Shift in Current Scaling Factor $\psi_t(i_t)$

#### Compiled source statement (`arXiv:2205.15440v1`)

Lines 154–155 state that at current rate $i_t = 0$ (0C), $\psi_t = 0$; at $i_t = 1$ (1C), $\psi_t = 1$ by definition; at $i_t = 2$ (2C), $\psi_t = 1.2956$; and that intermediary values of $\psi_t$ are estimated using linear interpolation (as plotted in Figure 3). Lines 159–163 display the formula

$$\psi_t(i_t) = \begin{cases} i_t & \text{if } 0 \le i \le 1 \\ 1 + 0.2956\, i_t & \text{if } 1 \le i \le 0. \end{cases}$$

#### Note

In the second branch of the displayed equation:
1. The interval guard $1 \le i \le 0$ has no real solutions ($1 \le i$ and $i \le 0$ are incompatible on $\mathbb{R}$), rather than $1 \le i \le 2$ (or $1 \le i$).
2. The affine expression $1 + 0.2956\, i_t$ omits the horizontal shift $(i_t - 1)$: evaluating $1 + 0.2956\, i_t$ gives $1.2956 \ne 1$ at $i_t = 1$ (creating a jump discontinuity at 1C) and $1.5912 \ne 1.2956$ at $i_t = 2$, contradicting the prose values $\psi(1) = 1$ and $\psi(2) = 1.2956$ and Figure 3.

Note that for the Sony US18650V3 parameters in Table 1 ($V_{\mathrm{nom}} = 3.7\text{ V}$, $I_{1C} = 2.15\text{ A}$, $P^{b,\max} = 5\text{ W}$), every power-feasible schedule satisfies $i_t \le \frac{5}{7.955} = \frac{1000}{1591} < 1$, so feasible Sony US18650V3 trajectories lie strictly inside the first branch $[0, 1]$ (`sonyUS18650V3Params_maxCurrentRate_lt_one`, `currentRate_lt_one_of_sonyUS18650V3`).

#### Counterexamples and amended statements (`Papers/arxiv_2205_15440/BatteryDegradation.lean`)

- **Counterexamples**:
  - `psiDisplayedBranch2_empty` proves `∀ i : ℝ, ¬ (1 ≤ i ∧ i ≤ 0)`.
  - `psiDisplayedFormula2_at_one_ne` and `psiDisplayedFormula2_at_two_ne` prove `psiDisplayedFormula2 1 ≠ 1` and `psiDisplayedFormula2 2 ≠ 12956 / 10000` for `psiDisplayedFormula2 i = 1 + (2956 / 10000) * i`.
- **Formalized statement**:
  - `psiScaling` defines the continuous piecewise-linear scaling function (`0` on $(-\infty, 0]$, `i` on $[0, 1]$, and `1 + 0.2956 * (i - 1)` on $[1, \infty)$), with `psiScaling_zero`, `psiScaling_one`, `psiScaling_two`, `psiScaling_affine_unique` (proving uniqueness of the affine interpolant through $(1, 1)$ and $(2, 1.2956)$), `continuous_psiScaling`, `monotone_psiScaling`, and `strictMonoOn_psiScaling_Ici`.

---

### 2. Subsection "Cost Model" (`Write_Up.tex`, lines 186–191) vs. Sections "Results" and "Discussion" (lines 292–294, 380–381): Battery-Power vs. Conversion-Adjusted Market Cost

#### Compiled source statement (`arXiv:2205.15440v1`)

Line 186 displays the cost objective as

$$C = \sum_{t}^T P_t^b \times \lambda_t$$

directly in terms of battery power $P_t^b$, and lines 189–190 introduce the conversion inefficiency factor $\eta = 0.95$ via $P_t^{b,\mathrm{ch}} = \eta P_t^{m,\mathrm{ch}}$ and $P_t^{b,\mathrm{dis}}\eta = P_t^{m,\mathrm{dis}}$ relating battery power $P_t^b$ to market power $P_t^m$, without rewriting $C$ in terms of $P_t^m$. Subsequently, Subsection "Baseline" (lines 292–293) and Section "Discussion" (lines 380–381) state that discharging yields revenue $\eta \lambda_t$ ($\eta < 1$) so that under constant positive prices, discharging and charging back to the same SOC incurs a strictly positive net cost, and therefore it never makes sense to charge regardless of $w_C \in [0, 1]$.

#### Note

If $C$ is evaluated literally as $\sum_{t=1}^T P_t^b \lambda_t$ without applying $\eta$ (`nominalCost`), then under any constant price $\lambda_t = p_{\mathrm{const}}$, every round-trip schedule returning to the initial SOC satisfies $\sum_{t=1}^T P_t^b = 0$ and hence incurs zero cost $C = p_{\mathrm{const}} \sum_t P_t^b = 0$ rather than a strictly positive cost. Expressing cost in signed market power $P_t^m$ (`stepMarketPower η p = p / η` for $p \ge 0$ and `η * p` for $p < 0$, summed in `marketCost`) matches the conversion equations in line 190 and recovers every analytical claim in Sections "Results" and "Discussion".

#### Counterexample and amended statements (`Papers/arxiv_2205_15440/CostAndScalarization.lean`)

- **Counterexample on Sony US18650V3**:
  - `nominalCost_eq_zero_of_sum_eq_zero` proves that `nominalCost (fun _ => pConst) P = 0` whenever `∑ t, P t = 0`.
  - `nominalCost_roundTrip_two_eq_zero` instantiates the nonzero feasible schedule `P = ![1, -1]` on `sonyUS18650V3Params` from `soc0 = 50` (satisfying `IsScheduleFeasible sonyUS18650V3Params 50 ![1, -1]` and returning to `SOC = 50`), proving `nominalCost (fun _ => pConst) ![1, -1] = 0` for every `pConst : ℝ`.
- **Formalized statement**:
  - `marketCost` evaluates $\sum_t P_t^m \lambda_t$ via `stepMarketPower η` (equal to `nominalCost` at $\eta = 1$ via `marketCost_one`), and `marketCost_roundTrip_pos`, `no_charging_optimal_of_const_price`, and `arbitrage_neg_marketCost_iff` establish the strict round-trip cost positivity ($0 < \eta < 1, p_{\mathrm{const}} > 0$), universal non-positivity of optimal constant-price schedules across all $w_C \in [0, 1]$, and exact $\lambda_{\mathrm{buy}} < \eta^2 \lambda_{\mathrm{sell}}$ varied-price arbitrage threshold.

---

### 3. Subsections "Consumer Modelling", "Predicted Prices", and "Future Work" (`Write_Up.tex`, lines 255, 259, 344, 349, 400): Pre-Selected Worst-Case Sample vs. Joint Minimax Objective

#### Compiled source statement (`arXiv:2205.15440v1`)

Line 255 states that the risk-averse consumer "will take $n_s$ samples and optimize over the worst case", while Figure 6's caption (line 259), Subsection "Predicted Prices" (lines 344, 349), and Section "Future Work" (line 400) clarify that the numerical experiment draws $n_s = 10$ Gaussian-process trajectories, pre-selects a single worst-case sample trajectory $\boldsymbol{\lambda}^{(s^*)}$, and optimizes over that single trajectory (noting joint optimization across all generated samples as future work).

#### Formalized statements (`GaussianProcessForecast.lean`, `ScheduleSynthesis.lean`)

Both interpretations are formalized and linked:
- **Pre-selected single worst-case sample**: `selectedSampleObjective` and `selectedSampleBatteryObjective` evaluate $f(\mathbf{P}; \boldsymbol{\lambda}^{(s^*)})$ on a chosen sample $s^*$, with global existence on the $24$-hour / $10$-sample horizon (`exists_isMinOn_selectedSampleBatteryObjective_twentyFour_ten`) and strict Pareto efficiency for interior weights $w_C \in (0, 1)$ (`isEfficient_of_isMinOn_selectedSampleBatteryObjective`).
- **Joint minimax across samples**: `riskAverseObjective` and `riskAverseBatteryObjective` formalize $\max_{s} f(\mathbf{P}; \boldsymbol{\lambda}^{(s)})$ over all $n_s$ samples, and `selectedSampleBatteryObjective_minimax_le` establishes the weak minimax inequality $\max_s \min_{\mathbf{P}} f(\mathbf{P}; \boldsymbol{\lambda}^{(s)}) \le \min_{\mathbf{P}} \max_s f(\mathbf{P}; \boldsymbol{\lambda}^{(s)})$.

## Source & Attribution

- **Title**: *Lithium-Ion Battery Charging Schedule Optimization to Balance Battery Usage and Degradation*
- **Author(s)**: Jacob Azoulay, Nico Carballal
- **Copyright**: Copyright © 2022 Jacob Azoulay, Nico Carballal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.15440 (`arXiv:2205.15440`, submitted 2022-05-30; single arXiv version `arXiv:2205.15440v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2205_15440/*.lean`) and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

This directory formalizes the mathematical content of `arXiv:2205.15440` (`arXiv:2205.15440v1`) in Lean 4 (`v4.36.0`, `module` system) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero `megatheorem` axioms, and zero open-conjecture hypotheses. All paper-specific declarations live inside `namespace Papers.arxiv_2205_15440`:

- **Formalized under standard Lean axioms**:
  - **Battery state-of-charge (SOC) dynamics, feasibility, and degradation** (`BatteryDegradation.lean`): discrete-time SOC update $SOC_t = SOC_{t-1} + \frac{P_t^b \Delta T}{V_{\mathrm{nom}} I_{1C}}$ and telescoping prefix-sum trajectory, power-rate and $[0, 100]$ SOC feasibility (`IsPowerFeasible`, `IsSocFeasible`, `IsScheduleFeasible`), nonemptiness, convexity, closedness, and compactness of `feasibleScheduleSet`, Sony US18650V3 parameters ($\Delta T = 1\text{ hr}$, $V_{\mathrm{nom}} = 3.7\text{ V}$, $I_{1C} = 2.15\text{ A}$, $P^{b,\max} = 5\text{ W}$ with maximum C-rate $1000/1591 < 1$), 1C cumulative degradation $d_t^{1C} = \lvert \delta_t^{1C} - \delta_{t-1}^{1C}\rvert$ with convex high-SOC increment comparison ($80\% \to 100\%$ strictly exceeding $40\% \to 60\%$), current-dependent scaling $\psi_t(i_t)$ (both the literal displayed formula discrepancy and the unique continuous piecewise-linear interpolant through $(0,0)$, $(1,1)$, and $(2, 1.2956)$), and quarter-square step degradation $d_t = \bigl(\frac{d_t^{1C}+\psi_t}{2}\bigr)^2 - \bigl(\frac{d_t^{1C}-\psi_t}{2}\bigr)^2 = d_t^{1C}\psi_t$ with zero-degradation characterization $D = 0 \iff \mathbf{P} = 0$.
  - **Market cost model, Pareto scalarization, baseline optima, and varied-price arbitrage** (`CostAndScalarization.lean`): both the literal battery-power sum $C_{\mathrm{nom}} = \sum_t P_t^b \lambda_t$ and the conversion-adjusted market cost $C = \sum_t P_t^m \lambda_t$ with round-trip inefficiency $\eta = 0.95$ ($P_t^m = P_t^b / \eta$ when charging and $\eta P_t^b$ when discharging), exact positive round-trip loss under constant prices, weighted bi-objective $f(\mathbf{P}) = w_C C + (1 - w_C) D$ bridged to `Multiobjective.weightedObj`, strict and weak Pareto efficiency (`Multiobjective.IsEfficient`, `Multiobjective.IsWeaklyEfficient`) and scalarization trade-off monotonicity, unique idle optimum $\mathbf{P} = 0$ at $w_C = 0$ for arbitrary price forecasts, impossibility of charging in any optimal constant-price schedule across all $w_C \in [0, 1]$ (`no_charging_optimal_of_const_price`), non-unique full-discharge global optima at $w_C = 1$ (single-step vs. uniform $1/12$ discharge over $T = 12$ hours), and the two-interval varied-price arbitrage threshold $\lambda_{\mathrm{buy}} < \eta^2 \lambda_{\mathrm{sell}}$.
  - **Gaussian process energy/price forecasting, polynomial curve fitting, and consumer models** (`GaussianProcessForecast.lean`): conditional hour-of-day prior mean $m(X_k)$ with $24$-hour periodicity and zero-match guard, squared-exponential and locally periodic covariance kernel $K(x, x') = \sigma^2 \exp\bigl(-\frac{2\sin^2(\pi\lvert x-x'\rvert/\rho)}{l_{\mathrm{per}}^2}\bigr)\exp\bigl(-\frac{(x-x')^2}{2 l_{\mathrm{exp}}^2}\bigr)$ instantiated at $(l_{\mathrm{exp}}, l_{\mathrm{per}}, \rho, \sigma) = (24, \frac{3}{7}, 24, 1000)$, unconditional positive semidefiniteness `Matrix.PosSemidef` of every finite Gram matrix, GP posterior mean $\boldsymbol{\mu}$ and Schur-complement covariance $\boldsymbol{\Sigma}$ realizing a genuine `ProbabilityTheory.multivariateGaussian` measure, zero predictive variance at observed hours, variance monotonicity across daily cycles toward $\sigma^2$, $24$-hour shift invariance, proportional price scaling $\hat{p} = \hat{E}/80000$, Vandermonde least-squares polynomial fitting and exact interpolation, and average, pre-selected single-sample (`selectedSampleObjective`), and minimax risk-averse (`riskAverseObjective`) consumer models over $n_s$ forecast samples.
  - **Non-differentiability cusps, quadratic penalty method, and central-difference Nesterov momentum** (`PenaltyOptimization.lean`): formal proofs of non-differentiability cusps of $\psi$, $d_t^{1C}$, and $d_t$ (including an interior cusp inside $[-5, 5]\text{ W}$ on Sony US18650V3), quadratic constraint penalty $p_q(\mathbf{P}) = \sum_t [\max(SOC_t - 100, 0)^2 + \min(SOC_t, 0)^2 + \max(\lvert P_t^b\rvert - P^{b,\max}, 0)^2]$ with exact zero-locus characterization $p_q(\mathbf{P}) = 0 \iff \text{feasible}$, convexity, sublevel compactness, Courant monotonicity and $\rho \to \infty$ cluster-point global optimality, second-order $O(h^2)$ central-difference numerical gradients, and two-point vs. velocity Nesterov momentum gradient descent (note: the source paper states no analytical convergence theorem; the formalization proves exact one-step convergence at $\alpha = 1/\mu$ for arbitrary $\beta$ and asymptotic convergence (`Filter.Tendsto`) for $0 \le \beta < 1$, $0 < \alpha < \frac{2(1+\beta)}{\mu(1+2\beta)}$—including $\beta = 0$, $0 < \alpha < 2/\mu$—on strongly convex isotropic quadratics).
  - **End-to-end GP consumer, penalty, and Pareto synthesis** (`ScheduleSynthesis.lean`): coupling GP price forecasts with average, pre-selected single-sample (`selectedSampleBatteryObjective`, Pareto-efficient on the selected trajectory), and $10$-sample $24$-hour minimax risk-averse (`riskAverseBatteryObjective`, linked by `selectedSampleBatteryObjective_minimax_le`) consumer battery optimization, global coercivity and attainment of the unconstrained penalized multi-objective $f(\mathbf{P}) + \rho p_q(\mathbf{P})$ on $\mathbb{R}^T$ with Courant convergence to feasible strictly Pareto-efficient schedules, and a joint non-vacuity witness on Sony US18650V3 and the paper's GP hyperparameters.
- **Empirical boundary**: Numerical trajectory plots generated by Python (`numpy`/`scipy`) over external Kaggle hourly load CSVs and multi-start 1,000-iteration hyperparameter sweeps in Section "Results" are computational experiments rather than deductive theorem statements.

## Module Mapping

| Source Section (`Write_Up.tex`) | Mathematical Content | Lean Module |
|:--- |:--- |:--- |
| Section "Approach" — Subsection "Battery Degradation Model" & Table 1 (lines 97–176) | `BatteryParams`, Sony US18650V3 parameters, `socStep`, `socTrajectory`, power/SOC feasibility, `stepDeg1C`, convex high-SOC sensitivity, `currentRate`, `psiScaling` (plus displayed-equation discrepancy), quarter-square `stepDegradation` & `totalDegradation` | [`BatteryDegradation.lean`](Papers/arxiv_2205_15440/BatteryDegradation.lean) |
| Section "Approach" (lines 89–96), Subsection "Cost Model" (lines 177–193), Section "Results" — "Baseline" & "Varied Prices" (lines 286–341), Section "Discussion" (lines 378–385) | `nominalCost`, conversion efficiency $\eta = 0.95$ & `marketCost`, `batteryObjVec` & `multiObjective`, `Multiobjective` Pareto frontier & trade-off monotonicity, $w_C = 0$ idle optimum, constant-price no-charging theorem for all $w_C \in [0,1]$, $w_C = 1$ non-unique full-discharge optima ($T = 12$), varied-price arbitrage threshold $\lambda_1 < \eta^2 \lambda_2$ | [`CostAndScalarization.lean`](Papers/arxiv_2205_15440/CostAndScalarization.lean) |
| Section "Approach" — Subsections "Cost Model Prediction", "Curve Sampling", & "Consumer Modelling" (lines 194–262) | Hour-matched periodic prior mean, locally periodic kernel (`Matrix.PosSemidef` Gram matrices), GP posterior mean/Schur covariance & `multivariateGaussian` law, uncertainty monotonicity & $24\text{h}$ periodicity, $\hat{E}/80000$ price scaling, Vandermonde polynomial least-squares fit, average, pre-selected single-sample, & minimax consumer models | [`GaussianProcessForecast.lean`](Papers/arxiv_2205_15440/GaussianProcessForecast.lean) |
| Section "Approach" — Subsection "Optimization Methods" (lines 263–282) | Non-differentiability cusps of $\psi$, $d_t^{1C}$, and $d_t$, quadratic penalty `quadPenalty` & `penalizedObjective`, Courant $\rho \to \infty$ feasibility & optimality, $O(h^2)$ central-difference gradient, Nesterov momentum gradient descent | [`PenaltyOptimization.lean`](Papers/arxiv_2205_15440/PenaltyOptimization.lean) |
| Section "Results" — Subsection "Predicted Prices" (lines 343–377) & cross-section synthesis | End-to-end GP average, pre-selected single-sample, & $10$-sample $24\text{h}$ minimax risk-averse battery objectives, unconstrained coercivity & Courant-to-Pareto convergence of `penalizedMultiObjective`, joint Sony US18650V3 + GP witness | [`ScheduleSynthesis.lean`](Papers/arxiv_2205_15440/ScheduleSynthesis.lean) |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2205_15440'
lake exe module-system 'Papers.arxiv_2205_15440'
```
