# On the Exactness of an Energy-Efficient Train Control Model Based on Convex Optimization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shaofeng Lu, Minling Feng, and Kunpeng Wu, *On the Exactness of an Energy-efficient Train Control model based on Convex Optimization* (`arXiv:2202.06303v1`).

## Formalization Notes

The notes below record boundary and interior hypotheses required to make Theorem 1 of Shaofeng Lu, Minling Feng, and Kunpeng Wu, *On the Exactness of an Energy-efficient Train Control model based on Convex Optimization* (`arXiv:2202.06303v1`) hold universally across all physical problem instances, together with formal counterexamples verified in Lean 4 under standard Lean axioms.

### 1. Terminal Quadratic Relaxation Constraint (Equation (11) vs. Assumption 2)

- **Source statement**: In Section 2.2 (Equation (11)), the quadratic relaxation inequality is stated only for $i = 1, 2, \dots, N-1$:
  $$\beta_i \ge v_i^2 \quad \text{for } i = 1, 2, \dots, N-1,$$
  leaving $\beta_N$ constrained only by $\beta_N \le V_{N,\lim}^2$ (Equation (12)). Later, Assumption 2 assumes $v_N^2 < \beta_N$, and Subsection 3.2 remarks that $\beta_N$ approaches $v_N^2$.
- **Note**: In the $N$-th segment energy equation (Equation (15)),
  $$F_N \Delta d = 0.5 M (\beta_N - \beta_{N-1}) + (A + B v_N + C \beta_N)\Delta d + M g \Delta H_N,$$
  the coefficient $0.5 M + C \Delta d > 0$ multiplies $\beta_N$ positively, while $\beta_N$ appears nowhere else when $v_N^2 \le \beta_N$ is omitted. Minimizing total energy therefore drives $\beta_N$ downward as far as permitted, so if $v_N^2 \le \beta_N$ is omitted then $\beta_N = 0 < v_N^2$ at every relaxed optimum whenever $\beta_N \ge 0$ is imposed (and down to the force/power lower bound, strictly below $v_N^2$, if $\beta_N$ is allowed to be negative).
- **Formal counterexample & repair**:
  - `Papers.arxiv_2202_06303.literalTerminalGapCounterexample` and `not_theorem1_literal` (`Counterexamples.lean`) construct a flat two-segment physical instance `literalTerminalGapParams` ($M g \Delta H_1 = 0$) where both problems attain global optima, every literal relaxed optimum (`IsRelaxedOptimal`) has $\beta_2 = 0 < v_2^2$, and the relaxed optimal objective is strictly smaller than every nonconvex feasible objective, directly refuting the literal Theorem 1 statement (`main_v1.tex:309–312`).
  - Enforcing $v_i^2 \le \beta_i$ across all $i = 1, \dots, N$ (`IsFullRelaxedFeasible`) repairs the terminal bound: `beta_last_eq_sq_of_brakePower_slack` (`ExactnessTheorem.lean`) proves $\beta_N = v_N^2$ at every full-horizon relaxed optimum under flat start and terminal braking-power slack (and `not_assumption2_at_fullRelaxedOptimal` in `Counterexamples.lean` shows Assumption 2, $v_N^2 < \beta_N$, cannot hold at such an optimum).

### 2. Braking-Power Slack on Non-Initial Segments (Subsection 3.1, Remark 1)

- **Source statement**: Subsection 3.1 and Remark 1 (`main_v1.tex:340–484`) argue that if $1 < \alpha_i v_i$ at an optimal solution of Model B, decreasing $v_i$ and decreasing $\alpha_i$ to $\tilde{\alpha}_i = \alpha_i - \varepsilon_{i,\alpha}$ (Equation (35)) while holding $F_i \Delta d$ constant preserves feasibility.
- **Note**: For segments $n < i$, $\alpha_n$ increases ($\tilde{\alpha}_n = \alpha_n + \varepsilon_{n,\alpha}$) with constant $F_n$, which automatically preserves $-P_{b,\max}\alpha_n \le F_n \le P_{t,\max}\alpha_n$. At segment $i > 1$ itself, however, $\alpha_i$ decreases while $F_i$ stays fixed; if the regenerative braking power bound $-P_{b,\max}\alpha_i = F_i$ is active (for instance on a steep downhill second segment), any reduction $\tilde{\alpha}_i < \alpha_i$ violates $-P_{b,\max}\tilde{\alpha}_i \le F_i$.
- **Formal counterexample & repair**:
  - `Papers.arxiv_2202_06303.part1Counterexample` (`ExactnessPart1.lean`) constructs a two-segment physical instance `part1CounterParams` with flat first segment ($M g \Delta H_1 = 0$) and steep downhill second segment where a feasible relaxed trajectory achieves strictly lower objective than every nonconvex feasible trajectory and any optimal relaxed trajectory satisfies $1 < \alpha_2 v_2$ with active braking power $-P_{b,\max}\alpha_2 = F_2$.
  - `alpha_eq_inv_vel_of_brakePower_slack_full` (`ExactnessTheorem.lean`) proves $\alpha_i = 1 / v_i$ for all segments under flat start and the single-sided non-initial braking-power slack $-P_{b,\max}\alpha_i < F_i$ ($i > 1$; segment $1$ needs no power-slack hypothesis because $F_1 > 0$ under flat start).

### 3. Interior Regenerative-to-Traction Transition Under Lossy Regeneration (Subsection 3.2)

- **Source statement**: Subsection 3.2 (`main_v1.tex:485–562`) perturbs an interior segment $i \in \{1, \dots, N-1\}$ with $v_i^2 < \beta_i$ by decreasing $\beta_i$ by $\varepsilon_{i,\beta} > 0$, increasing $v_i$ by $\varepsilon_{i,v} > 0$, and propagating variations backward to segment $1$ to reduce $F_1 \Delta d$.
- **Note**: Decreasing $\beta_i$ by $\delta > 0$ while holding $v_i, v_{i+1}, \beta_{i-1}, \beta_{i+1}$ fixed changes mechanical work by
  $$\Delta(F_i \Delta d) = -(0.5 M + C \Delta d)\delta < 0, \qquad \Delta(F_{i+1}\Delta d) = +0.5 M \delta > 0.$$
  Even when all force and power bounds have strict interior slack, if segment $i$ is in regenerative braking ($F_i < 0$) and segment $i+1$ is in traction ($F_{i+1} > 0$), the resulting change in electrical energy is
  $$\Delta E_i + \Delta E_{i+1} = \left(\frac{0.5 M}{\eta_t} - \eta_b(0.5 M + C \Delta d)\right)\delta,$$
  which is strictly *positive* whenever $\eta_b(0.5 M + C \Delta d) < 0.5 M / \eta_t$. In that regime, increasing $\beta_i$ up to $V_{i,\lim}^2$ strictly *decreases* total electrical energy.
- **Formal counterexample & repair**:
  - `Papers.arxiv_2202_06303.part2RegenTransitionCounterexample` and `not_theorem1_fullHorizon_unconditional` (`Counterexamples.lean`) construct a three-segment physical instance `part2CounterParams` with flat start ($M g \Delta H_1 = 0$), strict force and power slack everywhere, downhill braking on segment $2$ ($\eta_b = 1/4$), and uphill traction on segment $3$ ($\eta_t = 1$), proving that every full-horizon relaxed optimum attains $\beta_2 = 4 > v_2^2$ and strictly undercuts every nonconvex feasible trajectory.
  - `exactness_of_isFullRelaxedOptimal` (`ExactnessTheorem.lean`) establishes full-horizon exactness under flat start, non-initial braking-power slack, interior force/power slack, and the sign/efficiency condition $F_i > 0 \lor F_{i+1} < 0 \lor 0.5 M / \eta_t < \eta_b(0.5 M + C \Delta d)$ (with the sign-independent specialization `exactness_of_highRegenEff` and non-vacuity witness `exactness_of_highRegenEff_nonvacuous`).

### 4. Section 4 Urban Rail Route Discretization and Profile (Table 1 and Figure 1, lines 569–608)

- **Source statement**: Section 4 (`main_v1.tex:564–609`) specifies all 11 traction system parameters in Table 1 ($T = 260\text{ s}$, $M = 144\text{ t}$, $F_{t,\max} = F_{b,\max} = 230.81\text{ kN}$, $P_{t,\max} = P_{b,\max} = 2520\text{ kW}$, $\eta_t = 0.9$, $\eta_b = 0.6$, $A = 3.0016\text{ kN}$, $B = 2.016 \times 10^{-2}\text{ kN/(km/h)}$, $C = 6.9692 \times 10^{-4}\text{ kN/(km/h)}^2$) and describes an urban rail case with a steep downhill gradient between $3000\text{ m}$ and $4000\text{ m}$ (`main_v1.tex:599`), referencing external `Images/Figure1_speed_effort.pdf` (absent from the arXiv LaTeX archive) for the route's numeric discretization $N$, segment length $\Delta d$, gravitational constant $g$, gradient magnitude $\Delta H_i$, and varying speed-limit profile $V_{i,\lim}$.
- **Formalization**:
  - `Papers.arxiv_2202_06303.table1TrainParams` (`UrbanRailCase.lean`) captures the exact 11-parameter Table 1 family over arbitrary route data `(N, segLen, gravity, altDiff, speedLimit)`, together with `table1TrainParams_isPhysical`, `table1TrainParams_lossy_regen`, and the general exactness theorem `table1TrainParams_exactness`.
  - `Papers.arxiv_2202_06303.urbanRailParams` instantiates `table1TrainParams` on a concrete 4-segment $4000\text{ m}$ grid ($N = 4$, $\Delta d = 1000\text{ m}$, $g = 9.8\text{ m/s}^2$, uniform $16\text{ m/s}$ speed limit, and $-3\%$ downhill grade on $3000\text{–}4000\text{ m}$), yielding unconditional exactness (`urbanRail_exactness`) consistent with the Section 4 prose description.

### 5. Minor Notational Normalizations

- **Segment lengths (Equation (1))**: Equation (1) writes $D = \sum_{i=1}^N \Delta d_i$, whereas the preceding text in Section 2.1 and all subsequent equations (Equations (3)–(17)) use uniform segment length $\Delta d$; `TrainParams` represents uniform `segLen : ℝ` with `totalDistance = N * segLen`.
- **Upper/lowercase Davis coefficient (Assumption 1, Equation (24))**: Assumption 1 writes $c \beta_1$ for the quadratic Davis resistance term $C \beta_1$ (Equation (14)).
- **Traction efficiency division (Section 2.1, after Equation (9))**: The prose following Equation (9) writes $F_i \Delta d \eta_t$ for the traction branch defined by division $E_i \ge F_i \Delta d / \eta_t$ in Equation (8a); `minSegmentEnergy` follows Equations (8a)–(8b).
- **Index enumeration (Equation (34))**: Equation (34) prints $n = i, i-2, \dots, 1$, omitting $i-1$ in the displayed ellipsis; `part1PerturbTraj` applies the perturbation across all $n \in \{1, \dots, i\}$.
- **Perturbation sum (Equation (38))**: Equation (38) writes $\sum_{n=i+1}^{N-1} \alpha_n - \varepsilon_{N,\alpha}$ for the variation balance $\sum_{n=i+1}^{N-1} \varepsilon_{n,\alpha} - \varepsilon_{N,\alpha}$ matching Equation (33).

## Source & Attribution

- **Title**: *On the Exactness of an Energy-efficient Train Control model based on Convex Optimization*
- **Author(s)**: Shaofeng Lu, Minling Feng, Kunpeng Wu
- **Copyright**: Copyright © 2022 Shaofeng Lu, Minling Feng, Kunpeng Wu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.06303 (`arXiv:2202.06303v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**:
  - **Sections 2.1–2.2** (`Models.lean`): Formalizes the discrete $N$-segment nonconvex EETC problem (Model A) and both the literal relaxed problem (`v_i^2 \le \beta_i` for $1 \le i \le N-1$) and the full-horizon relaxed problem (`v_i^2 \le \beta_i` for $1 \le i \le N$, Model B), together with canonical lifting/projection maps, objective bounds, and existence of global optima via compactness.
  - **Subsection 2.3** (`Convexity.lean`, `ExactnessPart1.lean`): Formalizes the second-order conic program (SOCP) reformulation of $1 / v_i \le \alpha_i$ via `ProperCone.secondOrderCone`, the first-order gradient convexity characterization of $v_i^2 \le \beta_i$, and global convexity of the relaxed feasible sets and objective function.
  - **Section 3** (`ExactnessPart1.lean`, `ExactnessTheorem.lean`, `Counterexamples.lean`): Formalizes the backward variational chain calculus, sharp hyperbolic exactness ($\alpha_i = 1 / v_i$), sharp terminal and interior quadratic exactness ($\beta_i = v_i^2$), the repaired main exactness equivalence (`exactness_of_isFullRelaxedOptimal`), standing-assumption-compliant counterexamples (`part1Counterexample`, `literalTerminalGapCounterexample`, `part2RegenTransitionCounterexample`), and explicit universal refutations of the literal/unconditional claims (`not_theorem1_literal`, `not_theorem1_fullHorizon_unconditional`, `not_assumption2_at_fullRelaxedOptimal`); see `## Formalization Notes`.
  - **Section 4** (`UrbanRailCase.lean`): Formalizes the general 11-parameter Table 1 urban rail family (`table1TrainParams`) and its concrete 4-segment `4000` m specialization (`urbanRailParams`), proves a priori trajectory and regime bounds across the entire full-horizon relaxed feasible set (`urbanRail_feasible_regime`), and deduces unconditional parameter-level relaxation exactness (`urbanRail_exactness`) without calling an external numerical solver.

## Module Structure

All declarations reside in `namespace Papers.arxiv_2202_06303` across six modules in [`Papers/arxiv_2202_06303/`](Papers/arxiv_2202_06303/):

- [`Models.lean`](Papers/arxiv_2202_06303/Models.lean): `TrainParams`, `TrainParams.IsPhysical`, `NonconvexTraj`, `IsNonconvexFeasible`, `IsNonconvexOptimal`, `RelaxedTraj`, `IsRelaxedFeasible`, `IsFullRelaxedFeasible`, `IsRelaxedOptimal`, `IsFullRelaxedOptimal`, lifting/projection maps, and compactness attainment (`exists_isNonconvexOptimal_of_feasible`, `exists_isFullRelaxedOptimal_of_feasible`).
- [`Convexity.lean`](Papers/arxiv_2202_06303/Convexity.lean): `socpAffineLift`, `inv_le_iff_mem_secondOrderCone`, `convex_posHyperbolicEpigraph`, `quadRelaxFun`, `quadRelaxGrad`, `convexOn_iff_first_order_of_hasFDerivWithinAt`, `convex_sqLeEpigraph`, and concrete boundary/interior/exterior benchmarks.
- [`ExactnessPart1.lean`](Papers/arxiv_2202_06303/ExactnessPart1.lean): `convex_setOf_isRelaxedFeasible`, `convex_setOf_isFullRelaxedFeasible`, `firstSegForce_pos_of_flatStart`, backward chain definitions (`part1BetaChain`, `part1VelChain`, `part1AlphaChain`), `exists_part1_strict_descent`, `alpha_eq_inv_vel_of_isFullRelaxedOptimal`, and `part1Counterexample`.
- [`ExactnessTheorem.lean`](Papers/arxiv_2202_06303/ExactnessTheorem.lean): `exists_local_vel_strict_descent`, `alpha_eq_inv_vel_of_brakePower_slack_full`, `beta_last_eq_sq_of_brakePower_slack`, `beta_eq_sq_all_of_isFullRelaxedOptimal`, `exactness_of_isFullRelaxedOptimal`, `isFullRelaxedOptimal_toRelaxedTraj_of_isNonconvexOptimal`, `exactness_of_highRegenEff`, and `exactness_of_highRegenEff_nonvacuous`.
- [`Counterexamples.lean`](Papers/arxiv_2202_06303/Counterexamples.lean): `literalTerminalGapParams`, `literalTerminalGapCounterexample`, `part2CounterParams`, `part2Counter_strict_slack`, `part2RegenTransitionCounterexample`, `not_theorem1_literal`, `not_theorem1_fullHorizon_unconditional`, and `not_assumption2_at_fullRelaxedOptimal`.
- [`UrbanRailCase.lean`](Papers/arxiv_2202_06303/UrbanRailCase.lean): `table1TrainParams`, `table1TrainParams_exactness`, `urbanRailParams`, `urbanRailCruiseTraj`, `urbanRail_feasible_regime`, and `urbanRail_exactness`.
