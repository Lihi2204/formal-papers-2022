# Age-of-Updates Optimization for UAV-assisted Networks (`arXiv:2209.05370`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Age-of-Updates Optimization for UAV-assisted Networks*
- **Author(s)**: Mouhamed Naby Ndiaye, El Houcine Bergou, Mounir Ghogho, Hajar El Hammouti
- **Copyright**: Copyright © 2022 Mouhamed Naby Ndiaye, El Houcine Bergou, Mounir Ghogho, Hajar El Hammouti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.05370 (`arXiv:2209.05370v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Scope

This directory formalizes the mathematical model, expectation results, optimization problem, reformulation and convexity analysis, and randomized association procedures from *Age-of-Updates Optimization for UAV-assisted Networks* (`arXiv:2209.05370`, compiled `main.tex`). All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no additional axioms.

- **Scope**: Formalizes all mathematical definitions, equations, lemmas, and the U2B/I2U/JAS stochastic association procedures in Sections II–V of `main.tex` (Algorithm 1's numerical interior-point solver execution and Section VI's simulation plots are empirical numerical experiments).
- **Discrepancies and repairs**: Several statements in Lemma 1 and Section IV / Lemma 2 require qualification or correction as written; each discrepancy, a Lean counterexample on genuine model objects, and the corresponding repaired statement are recorded in [Formalization Notes](#formalization-notes).

## Section-to-Module Map

| Paper section | Module | Main formal content |
| :--- | :--- | :--- |
| Section II.A–II.B | `Papers/arxiv_2209_05370/SystemModel.lean` | `UavNetwork`, `IsWellPosed`, Rician channel `ricianChannel`, 3D Euclidean distances (`deviceUavDist`, `uavBsDist`), SNRs, base-2 Shannon rates (`deviceUavRate`, `uavBsRate`), flight time and energy decomposition (`uavEnergy`), and well-posed benchmark `sampleNetwork` |
| Section II.C (AoU & Lemma 1) | `Papers/arxiv_2209_05370/AgeOfUpdates.lean` | `IsBernoulliIndicator`, recursive AoU `deviceUavAoU`, `uavAoU`, `globalAoU`, deterministic-age and unconditional expectation theorems (`expected_globalAoUWithAge_eq`, `expected_globalAoU_eq`, `expected_deviceUavAoU_succ`), and 4-point counterexample `counterexample_literal_lemma1_ne` |
| Section III (Problem $\mathcal{P}$) | `Papers/arxiv_2209_05370/ProblemFormulation.lean` | `Schedule`, `expectedAoUObjective`, constraints `(13)`–`(17h)` (`DeviceRateConstraint`, `UavRateConstraint`, `EnergyBudgetConstraint`, `CollisionAvoidanceConstraint`, `AssocProbConstraint`, `BoxBoundsConstraint`), `IsFeasibleSchedule`, `optimalExpectedAoU`, and non-degenerate feasibility witness `feasibleSampleSchedule_isFeasible` |
| Section IV (Reformulation & Lemma 2) | `Papers/arxiv_2209_05370/ConvexReformulation.lean` | Slack/McCormick analysis (`linearizedAoUObjective`, `IsMcCormickSlack`, `mccormick_sInf_le_optimalExpectedAoU`), repaired rate equivalences (`deviceRate_iff_exp_le`, `deviceRateConstraint_iff_exists_slack`, `uavRateConstraint_iff_exists_slack`), convexity (`convexOn_exp_div`, `convexOn_rateReformulation`, `strictConvexOn_inv_sq`), and non-convexity / typo counterexamples |
| Section V (U2B, I2U, Algorithm 1 JAS) | `Papers/arxiv_2209_05370/SchedulingAlgorithm.lean` | Uniform `[0, 1]` U2B indicator (`u2bEvent_prob`, `u2bIndicator_isBernoulli`), categorical `PMF (Option U)` I2U sampler (`i2uPmf`, `i2uIndicator_isBernoulli`) and quantized virtual list (`quantizedVirtualList`, `exampleVirtualList`), and finite-horizon product space `jasMeasure` proving `jas_expected_deviceUavAoU_succ`, `jas_expected_globalAoU_eq`, and `jas_sum_expected_globalAoU_eq_objective` |
| Umbrella export | `Papers/arxiv_2209_05370.lean` | Publicly re-exports all five submodules |

## Formalization Notes

All references below are to the compiled text of `main.tex` (`arXiv:2209.05370`, 2022-09-12), strictly before `\end{document}`.

### 1. Random previous-slot age in Lemma 1 (Section II.C, lines 322–356)

- **Source statement**: Lemma 1 (`\label{lemma1}`, Eq. `\ref{expectedAoU}`) states that under independence of $A_{i,u}[k]$ and $B_u[k]$,
  $$\mathbb{E}(\mathrm{AoU}[k+1]) = \sum_{u \in \mathcal{U}} \sum_{i \in \mathcal{I}} \left(T_{i,u}[k-1] a_{i,u}[k-1] + (1 - b_u[k]) - T_{i,u}[k-1] a_{i,u}[k-1] b_u[k]\right),$$
  and the calculation in Eq. (`\ref{prooflemma1}`) pulls $T_{i,u}[k-1]$ outside $\mathbb{E}[\cdot]$.
- **Discrepancy**: By Eq. (`\ref{Tiu}`), $T_{i,u}[k-1]$ depends recursively on the random variables $A_{i,u}[0], \dots, A_{i,u}[k-2]$ and is therefore random whenever $k \ge 2$ and some $a_{i,u}[m] \in (0, 1)$. Consequently, the literal right-hand side remains $\omega$-dependent and need not equal the deterministic scalar $\mathbb{E}(\mathrm{AoU}[k+1])$. (In addition, Eq. (9) writes $(\sum_{i \in \mathcal{I}} T_{i,u}[k-1] A_{i,u}[k-1] + 1)(1 - B_u[k])$, whereas Eq. (`\ref{GlobalAOU}`) distributes $+1$ inside the sum over $i \in \mathcal{I}$.)
- **Counterexample**: In `Papers/arxiv_2209_05370/AgeOfUpdates.lean`, `counterexample_expected_globalAoU_eq`, `counterexample_literal_rhs_true_false`, `counterexample_literal_rhs_false_false`, and `counterexample_literal_lemma1_ne` construct a four-point uniform probability space `Bool × Bool` with $I = 1$, $U = 1$, $k = 2$, $a_{0,0}[0] = a_{0,0}[1] = 1/2$, and $b_0[2] = 0$, showing $\mathbb{E}[\mathrm{AoU}[3]] = 5/4$ while the literal right-hand side takes the value $1$ at `(true, false)` and $3/2$ at `(false, false)`.
- **Repaired statements**:
  1. When previous-slot ages are treated as deterministic constants `Tval : I → U → ℝ` (equivalently, conditioning on the past up to slot $k - 2$), `expected_globalAoUWithAge_eq` proves the formula verbatim.
  2. For the stochastic recurrence `deviceUavAoU`, under mutual temporal independence (`iIndepFun`), `expected_globalAoU_eq` proves the exact unconditional identity with `T_{i,u}[k-1]` replaced by $\mathbb{E}[T_{i,u}[k-1]]$, together with the expectation recurrence `expected_deviceUavAoU_succ`.

### 2. Uncoupled slack variable in the objective linearization (Section IV, lines 465–474)

- **Source statement**: Section IV introduces $t_k = a_{i,u}[k-1] b_u[k]$ with $0 \le t_k \le 1$ and replaces $a_{i,u}[k-1] b_u[k]$ by $t_k$ in the objective, yielding a linear function.
- **Discrepancy**: In addition to $t_k$ omitting the $(i, u)$ indices, imposing only $t_k \in [0, 1]$ without a linking constraint decouples $t_k$ from $a_{i,u}[k-1] b_u[k]$ and strictly lowers the objective (whenever $T_{i,u}[k-1] > 0$ and $a_{i,u}[k-1] b_u[k] < 1$, minimizing over $t_k \in [0, 1]$ forces $t_k = 1$, which can even make the linearized objective negative), whereas retaining the equality $t_{i,u,k} = a_{i,u}[k-1] b_u[k]$ reintroduces a non-convex bilinear equality constraint.
- **Counterexample and repair**: In `Papers/arxiv_2209_05370/ConvexReformulation.lean`, `uncoupled_slack_strictly_smaller_example` exhibits a schedule on `feasibleSampleNetwork` where the uncoupled slack objective is $-20/3 < 0 < 80/3 = \text{expectedAoUObjective}$, and `mccormick_not_exact_examples` shows strict inequality for the convex McCormick envelope (`IsMcCormickSlack`). Exact equality holds when $t_{i,u,k} = a_{i,u}[k-1] b_u[k]$ (`linearizedAoUObjective_eq`), while the McCormick constraints provide a valid convex lower bound (`linearizedAoUObjective_le_of_mul_le`, `mccormick_sInf_le_optimalExpectedAoU`).

### 3. Logarithm base, noise-power factor, and convexity in Lemma 2 (Section IV, lines 476–508)

- **Source statement**: Lemma 2 (`\label{prop1}`, Eqs. `\ref{conv_rate_Iot}`–`\ref{t1}`, i.e., `(18)`–`(19)`) claims that the IoT rate constraint (`\ref{third:b}`, Eq. `(13)`) can be rewritten as
  $$\frac{e^{\left(\frac{\bar{R}_I}{a_{i,u}[k]\Lambda_{i,u}^D}\right)} - 1}{P_i^D / \sigma^{-2} |\widehat{\Delta}_{i,u}[k]|^2 \beta_0} - t_1 \le 0, \qquad \frac{1}{(x_u[k] - x_i)^2 + (y_u[k] - y_i)^2 + (z_u[k])^2} - t_1 = 0,$$
  and that the functions defining both equations are convex.
- **Discrepancies**:
  1. Because the rate $R_{i,u}^D[k]$ in Eq. (4) uses $\log_2$, inverting it produces $2^{\bar{R}_I / (a_{i,u}[k] \Lambda_{i,u}^D[k])} - 1 = \exp(\bar{R}_I \ln 2 / (a_{i,u}[k] \Lambda_{i,u}^D[k])) - 1$ rather than $\exp(\bar{R}_I / (a_{i,u}[k] \Lambda_{i,u}^D[k])) - 1$. Moreover, Eq. (`\ref{conv_rate_Iot}`) prints `/` instead of `*` before $\sigma^{-2}$ in the denominator (turning $P_i^D \sigma^{-2}$ into $P_i^D \sigma^2$).
  2. While the univariate map $x \mapsto e^{c/x}$ (`convexOn_exp_div`) and the 2D function $(a, t_1) \mapsto (e^{c/a} - 1)/K - t_1$ (`convexOn_rateReformulation`) are convex on $(0, \infty)$ and $(0, \infty) \times \mathbb{R}$, and the 1D scalar map $d \mapsto 1/d^2$ is strictly convex on $(0, \infty)$ (`strictConvexOn_inv_sq`), the 3D position map $w \mapsto \|\mathbf{q}_i - w\|_2^{-2}$ in Eq. (`\ref{t1}`) is **not** convex on $\mathbb{R}^3 \setminus \{\mathbf{q}_i\}$ (even on the upper half-space $z > 0$). Furthermore, Eq. (`\ref{t1}`) is a non-affine equality constraint whose solution set is not convex.
- **Counterexamples and repairs**: In `Papers/arxiv_2209_05370/ConvexReformulation.lean`,
  - `base_e_vs_base_2_rate_counterexample` and `base_e_vs_base_2_uavNetwork_counterexample` show valid rates satisfying (`\ref{third:b}`) that fail the base-$e$ inequality without $\ln 2$;
  - `printed_noise_typo_too_weak_counterexample` and `printed_noise_typo_too_strong_counterexample` show the printed $P / \sigma^{-2}$ denominator can both accept infeasible rates ($\sigma^2 = 100$) and reject feasible rates ($\sigma^2 = 1/100$);
  - `inv_sq_dist_not_convexOn`, `inv_sq_dist_not_convexOn_halfspace`, and `inv_sq_dist_sub_not_convexOn` refute convexity of $w \mapsto \|\mathbf{q}_i - w\|_2^{-2}$ and $(w, t_1) \mapsto \|\mathbf{q}_i - w\|_2^{-2} - t_1$ via midpoint evaluation at $(\mathbf{q}_0 \pm 1, \mathbf{q}_1, \mathbf{q}_2 + 1)$ ($1 > 1/2$);
  - `rate_eq_constraint_nonconvex` refutes convexity of the equality locus of (`\ref{t1}`);
  - `deviceRate_iff_exp_le`, `deviceRateConstraint_iff_exp_le`, and `deviceRateConstraint_iff_exists_slack` (together with `uavRateConstraint_iff_exp_le` and `uavRateConstraint_iff_exists_slack`) establish the exact algebraic equivalence with the corrected $\ln 2$ factor, $\sigma^2$ placement, and auxiliary slack variables.

### 4. Non-convexity of remaining constraints in Problem $\mathcal{P}$ (Section IV, line 525)

- **Source statement**: After Lemma 2, line 525 states: *"Note all the remaining constraints in the definition of Problem $\mathcal{P}$ are convex."*
- **Discrepancy**: Two remaining constraints of Problem $\mathcal{P}$ are non-convex in general:
  1. The collision-avoidance constraint (`\ref{dist}`, Eq. `(16)`), $\|w_u[k] - w_v[k]\|_2 \ge d_{\min}$ ($u \ne v$), defines the complement of an open Euclidean ball, which is non-convex whenever $d_{\min} > 0$ and $|\mathcal{U}| \ge 2$.
  2. The energy constraint (`\ref{third:f}`, Eq. `(15)`), $b_u[k] E_u[k] \le E_u^{\max}$, multiplies $b_u[k]$ by $E_u[k]$ (which depends linearly on $\|w_u[k] - w_u[k+1]\|_2$ whenever $P_u^f \ne P_u^h + P_u^U[k]$), making it bilinear and non-convex jointly in $(b, w)$.
- **Counterexamples**: In `Papers/arxiv_2209_05370/ConvexReformulation.lean`, `collision_avoidance_nonconvex` and `feasible_set_not_convex_collision` exhibit two feasible schedules on `feasibleSampleNetwork` whose midpoint violates collision avoidance ($0 < d_{\min}$), while `energy_constraint_nonconvex` and `energyBudgetConstraint_not_convex` exhibit two schedules on the well-posed `energyCounterexampleNetwork` satisfying all probability, box, flight-time, and energy constraints whose midpoint violates the energy budget ($8 > 3$).
