# Formalization of `arXiv:2201.02021v1`: Nonlinear Optimal Guidance for Fixed-Time Impact on a Stationary Target

This directory formalizes the mathematical results of Kun Wang, Zheng Chen, Han Wang, and Jun Li,
*Nonlinear Optimal Guidance for Fixed-Time Impact on a Stationary Target* (`arXiv:2201.02021v1`),
in Lean 4 under `namespace Papers.arxiv_2201_02021` and **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s. All sound definitions, frame symmetries,
Pontryagin necessary conditions, existence theorems, repaired optimality conditions, parameterized
completeness (Lemmas 1–4 and Lemma 6) are proved in full; **Lemma 5** is formally refuted under
standard Lean axioms (`ParamRefutation.lean`), and **Procedure 1**, which depends on Lemma 5 for
global optimality of sampled trajectories, is omitted (see
[Refuted Key Results](#refuted-key-results) and [Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *Nonlinear Optimal Guidance for Fixed-Time Impact on a Stationary Target*
- **Author(s)**: Kun Wang, Zheng Chen, Han Wang, Jun Li
- **Copyright**: Copyright © 2022 Kun Wang, Zheng Chen, Han Wang, Jun Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.02021 (`arXiv:2201.02021v1`); DOI: https://doi.org/10.2514/1.G006666; arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

Lemma 5 (Eq. (19), `main.tex:416–425`; Appendix B, `main.tex:937`; `arXiv:2201.02021v1`) claims that for every $(\alpha, \beta) \in (0, \infty) \times [0, \pi]$ and $t \in [0, T(\alpha, \beta)]$, the parameterized point $(R(t, \alpha, \beta), \Sigma(t, \alpha, \beta), t)$ lies in $\mathcal{F}_P$ and its reversed parameterized control is optimal. Under standard Lean axioms only, the formalization proves four refutation theorems:

- `Papers.arxiv_2201_02021.lemma5_refuted_pi_sixth_nonoptimal` — at $(\alpha, \beta) = (1, \pi / 6)$ and $t = s_1 = \mathrm{halfPeriod}(1, \pi / 6) < T(1, \pi / 6)$, the state is strictly interior in `IsPolarFeasible` yet fails optimality because $\cos \Sigma$ attains $-1$ at an interior time (`lemma1_repaired`).
- `Papers.arxiv_2201_02021.lemma5_refuted_figure8_zero_radius` — at a figure-8 parameter $\beta^* \in (\pi / 6, \pi / 2)$ with $\alpha = 1$, $T(1, \beta^*) = \top$ while $R(s_1, 1, \beta^*) = 0$, violating $r_c > 0$ in $\mathcal{F}_P$.
- `Papers.arxiv_2201_02021.lemma5_refuted_figure8_circle_comparison` — at the same figure-8 parameter $\beta^*$ and $t_2 = (5 / 2) s_1 < T(1, \beta^*)$, $(R(t_2), \Sigma(t_2), t_2) \in \mathcal{F}_P$ is strictly interior, yet a constant-turn $2\pi$ circle around $(0, 0, 0)$ strictly beats the parameterized control in `controlEffort`.
- `Papers.arxiv_2201_02021.lemma5_literal_disproof` — explicit negation of the universal Lemma 5 statement (over $[0, T]$, strict-interior $(0, T)$ variants, and single-valuedness of $C$).

Joint non-vacuity of the standing and local hypotheses of the repaired interior theorems and refutations is proved in `Papers.arxiv_2201_02021.standing_hypotheses_nonvacuous`. See [Formalization Notes](#formalization-notes) for the full analysis of repaired local discrepancies (Eq. (14), $\mathcal{F}_P$, Lemmas 1–4, $T(\alpha, \beta)$) and the Lemma 5 refutations.

Downstream results omitted (depend on refuted Lemma 5): Procedure 1 (`main.tex:469–493`, `144`, `741`).

## Scope Notes

- Section 5 (Numerical Simulations, `main.tex:530–862`) and Section 6 (Conclusions, `main.tex:867–869`) report neural-network training/numerical simulations and prose conclusions rather than mathematical theorems or lemmas.

## Module Map

- [`Papers/arxiv_2201_02021.lean`](Papers/arxiv_2201_02021/) — Umbrella module re-exporting all 10 submodules.
- [`Problem.lean`](Papers/arxiv_2201_02021/Problem.lean) — Section 2 (Eq. (1), Problem 1): $L^2$ controls, trajectory integration, uniqueness of $C^1$ solutions, collinear straight-line optimum, and Bellman tail optimality.
- [`Kinematics.lean`](Papers/arxiv_2201_02021/Kinematics.lean) — Polar frame kinematics (Eqs. (11) and (13)), reachability bound $r_0 \le t_f$, sign-discrepancy witness `eq_sigma_t_sign_discrepancy` for Eq. (14), and repaired polar feasible set `IsPolarFeasible`.
- [`Symmetries.lean`](Papers/arxiv_2201_02021/Symmetries.lean) — Rotation, reflection, and space-time scaling invariances; set-valued optimal guidance command relation `IsOptimalInitialControl` and Lemma 3; constant-speed kinematics and Lemma 6 (Eq. (21)).
- [`Pontryagin.lean`](Papers/arxiv_2201_02021/Pontryagin.lean) — Section 3.1 Pontryagin Maximum Principle necessary conditions (Eqs. (2)–(6)), transversality, costate ODE, and nondegeneracy on $r_0 < t_f$.
- [`ParameterizedSystem.lean`](Papers/arxiv_2201_02021/ParameterizedSystem.lean) — Global Carathéodory solution to Eq. (10), Eq. (16) observables, Grönwall continuity in $\beta$, pendulum subsystem $(\xi, \eta, \psi)$, and energy conservation.
- [`PendulumLoops.lean`](Papers/arxiv_2201_02021/PendulumLoops.lean) — Pendulum half-period $s_1$, $2 s_1$-periodicity, positivity of `paramD`, look-angle reversal $\cos \Sigma = -1$ for $(1, \pi/6)$, and existence of the figure-8 parameter $\beta^* \in (\pi/6, \pi/2)$.
- [`Existence.lean`](Papers/arxiv_2201_02021/Existence.lean) — Constructive feasibility on $r_0 < t_f$, direct-method existence of $L^2$ optimal controls via weak compactness, and exact Cartesian/polar existence equivalences.
- [`OptimalityConditions.lean`](Papers/arxiv_2201_02021/OptimalityConditions.lean) — Exponential uniqueness along extremals, boundary counterexamples ($r_0 = t_f$), and repaired Lemmas 1 and 2 on $r_0 < t_f$.
- [`ParamCompleteness.lean`](Papers/arxiv_2201_02021/ParamCompleteness.lean) — Counterexample to single-valued $C$ (`not_exists_singleValued_command`), extended-real exit time `paramExitTime`, boundary failure of Lemma 4 at $r_c = t_g$, and repaired Lemma 4 on $r_c < t_g$.
- [`ParamRefutation.lean`](Papers/arxiv_2201_02021/ParamRefutation.lean) — Reversed parameterized trajectory/extremal identification, the three Lemma 5 refutations and `lemma5_literal_disproof`, and `standing_hypotheses_nonvacuous`.
- [Formalization Notes](#formalization-notes) — Detailed discrepancy and Lemma 5 refutation notes.

## Formalization Notes

This section records mathematical discrepancies identified during the Lean 4 formalization of
Kun Wang, Zheng Chen, Han Wang, and Jun Li, *Nonlinear Optimal Guidance for Fixed-Time Impact on a
Stationary Target* (`arXiv:2201.02021v1`, DOI `10.2514/1.G006666`, `main.tex`),
together with exact formal counterexamples, repairs, and the formal refutation of Lemma 5. All
Lean declarations cited below live in `namespace Papers.arxiv_2201_02021` and are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Local Discrepancies Repaired in the Formalization

#### 1.1 Sign of $\cos \sigma(t)$ in Eq. (14) (`main.tex:355–360`, `930`)
- **Paper text**: Section 3.3 defines $\sigma = \pi + \lambda - \theta$ (`main.tex:334`) and
  writes $\dot{r}(t) = -\cos \sigma(t)$ in Eq. (13) (`main.tex:337`), but writes
  $\cos \sigma(t) = (x(t)\cos\theta(t) + y(t)\sin\theta(t)) / \sqrt{x(t)^2 + y(t)^2}$ in
  Eq. (14) (`main.tex:355–360`) and in Appendix B (`main.tex:930`), omitting the
  leading minus sign (cf. Eq. (16) at `main.tex:391`, where the minus sign is present
  inside $\arccos$).
- **Witness and repair**: `eq_sigma_t_sign_discrepancy` (`Kinematics.lean`) exhibits a straight-line
  inward trajectory where the unsigned expression evaluates to $-1$ while $r'(t) = -1$ requires
  $\cos \sigma = 1$. `cosLookAngle` and `lookAngle` (`Kinematics.lean`) include the minus sign.

#### 1.2 Boundary Conditions of $\mathcal{F}_P$ (Eq. (15), `main.tex:363–367`)
- **Paper text**: Line 365 defines $\mathcal{F}_P = \{(r_c, \sigma_c, t_g) \mid r_c > 0, \sigma_c \in [0, \pi], t_g > 0\}$
  while lines 366–367 describe $\mathcal{F}_P$ as the set of polar states admitting an optimal
  trajectory hitting $(0, 0)$ at time $t_g$.
- **Witness and repair**: Unit-speed motion $|\dot{r}| \le 1$ forces $r_c \le t_g$, and equality
  $r_c = t_g$ forces straight-line collision $\sigma_c = 0$ (`dist_le_time_of_isFeasibleControl` and
  `straight_line_of_feasible_eq` in `Kinematics.lean`). `IsPolarFeasible` includes both
  $r_c \le t_g$ and $r_c = t_g \implies \sigma_c = 0$, and `isPolarFeasible_iff_exists_isFeasibleControl` /
  `isPolarFeasible_iff_exists_isOptimalControl` (`Existence.lean`) prove exact equivalence with
  Problem 1 feasibility and optimality.

#### 1.3 Lemma 1 (`main.tex:226–235`; Appendix A, `main.tex:879–893`)
- **Paper text**: Lemma 1 states unconditionally that no optimal extremal trajectory can have a
  velocity vector collinear with the line of sight ($|\cos \sigma(\bar{t})| = 1$, Eq. (7)) at any
  $\bar{t} \in (0, t_f)$.
- **Counterexample and proof gap**: When $r_0 = t_f$ ($r_0 = t_f = 2$, $(x_0, y_0, \theta_0) = (-2, 0, 0)$),
  the straight-line extremal $u \equiv 0$ is globally optimal yet satisfies $|\cos \sigma(1)| = 1$
  (`lemma1_counterexample_on_boundary` in `OptimalityConditions.lean`). Furthermore, Appendix A's
  reflection argument ($\hat{u} = -u$ on $[\bar{t}, t_f]$) assumes $\hat{u}$ is necessarily
  discontinuous at $\bar{t}$, omitting the case $u(\bar{t}) = 0$ (where $\hat{u}$ stays continuous
  unless $\dot{u}(\bar{t}) = 0$ is also ruled out).
- **Repair**: Under the strict interior condition $r_0 < t_f$, `interior_velocity_not_collinear_of_optimal`,
  `lemma1_repaired_interior_polar`, and `lemma1_repaired` (`OptimalityConditions.lean`) establish the
  full claim via exponential uniqueness (`eq_zero_of_isExtremal_of_zero_deriv_zero`).

#### 1.4 Lemma 2 (`main.tex:237–239`; Appendix A, `main.tex:896–898`)
- **Paper text**: Lemma 2 asserts without $r_0 < t_f$ that an extremal control with two distinct
  interior zeros $t_1, t_2 \in (0, t_f)$ cannot be optimal, and Appendix A infers from collinearity
  of $(x(t_1), y(t_1))$, $(x(t_2), y(t_2))$, and $(0, 0)$ that $|\cos \sigma(\bar{t})| = 1$ holds
  at some $\bar{t} \in (t_1, t_2)$.
- **Counterexample and proof gap**: At $r_0 = t_f = 2$, the straight-line optimal control $u \equiv 0$
  vanishes at $t_1 = 1/2$ and $t_2 = 1$ (`lemma2_counterexample_on_boundary`). Moreover, in
  Appendix A's collinearity argument, one of the trajectory points can hit the origin $(0, 0)$ (which
  occurs along figure-8 parameters), where the normalized look-angle cosine is undefined.
- **Repair**: Under $r_0 < t_f$, `lemma2_repaired` (`OptimalityConditions.lean`) rules out both
  origin passage and interior collinearity via the pendulum half-period $s_1$ and intermediate
  value analysis of `paramD`.

#### 1.5 Optimal Guidance Command $C(r_c, \sigma_c, t_g)$ and Lemma 3 (`main.tex:344–348`, `501`, `901–902`)
- **Paper text**: Section 3.3 treats the optimal control command $C(r_c, \sigma_c, t_g)$ as a
  single-valued function of $(r_c, \sigma_c, t_g)$ satisfying $C(r_c, \sigma_c, t_g) = -C(r_c, -\sigma_c, t_g)$
  in Lemma 3 (and likewise in Eq. (21) of Lemma 6, `main.tex:501`).
- **Counterexample and repair**: At $(r_c, \sigma_c, t_g) = (1, 0, 2)$ (so $r_c < t_g$ and $\sigma_c = 0$),
  reflection gives two distinct opposite optimal initial controls $u_1 \ne -u_1$ sharing the same
  polar state (`lemma3_single_valued_counterexample` in `ParamCompleteness.lean`), so no globally
  single-valued command function $C$ exists (`not_exists_singleValued_command`). The formalization
  models the command via the set-valued relation `IsOptimalInitialControl` (`Symmetries.lean`),
  proving `isOptimalInitialControl_neg_iff` (Lemma 3) and `lemma6_speed_scaling` /
  `lemma6_isOptimalInitialControl` (Lemma 6, which also holds for all $t_g > 0$ without needing
  $t_g < \bar{t}_g$).

#### 1.6 Parameterized Exit Time $T(\alpha, \beta)$ (Eq. (17), `main.tex:398`)
- **Paper text**: Line 398 defines $T(\alpha, \beta) = \min \{t > 0 \mid \cos[\Sigma(t, \alpha, \beta)] = 1\}$.
- **Discrepancy and repair**: For $\beta \in \{0, \pi\}$, $\cos \Sigma(t, \alpha, \beta) = 1$ for all
  $t > 0$, so $\{t > 0 \mid \cos[\Sigma(t, \alpha, \beta)] = 1\} = (0, \infty)$ attains no minimum
  (`paramExitTime_endpoint_no_min` in `ParamCompleteness.lean`, where `paramExitTime α β = 0`).
  Conversely, for figure-8 parameters $\beta^* \in (\pi/6, \pi/2)$ at $\alpha = 1$, the set is empty
  (`lemma5_refuted_figure8_zero_radius`). `paramExitTime` formalizes $T(\alpha, \beta)$ in
  `WithTop ℝ` via `sInf` over $\{t > 0 \mid R(t, \alpha, \beta) > 0 \wedge \cos \Sigma(t, \alpha, \beta) = 1\}$
  (excluding singular $R = 0$ times where $\cos \Sigma$ is undefined, and taking $\top$ when empty).

#### 1.7 Lemma 4 (Eq. (18), `main.tex:402–413`; Appendix B, `main.tex:907–934`)
- **Paper text**: Lemma 4 states that every $(r_c, \sigma_c, t_g) \in \mathcal{F}_P$ is realized by
  some $(\alpha, \beta) \in (0, \infty) \times [0, \pi]$ with $t_g \in (0, T(\alpha, \beta)]$.
- **Counterexample and proof gap**: At the boundary $(r_c, \sigma_c, t_g) = (1, 0, 1) \in \mathcal{F}_P$,
  no $(\alpha, \beta) \in (0, \infty) \times [0, \pi]$ attains $R(1, \alpha, \beta) = 1$ with
  $\cos \Sigma \ne 1$ on $(0, 1)$ or $1 \le T(\alpha, \beta)$ (`lemma4_endpoint_counterexamples` in
  `ParamCompleteness.lean`). Moreover, Appendix B (`main.tex:927–932`) does not verify that the
  costate sign $p_y' > 0$ ($\beta \in (0, \pi)$) holds after rotating $\theta(t_f) = 0$.
- **Repair**: `lemma4_repaired_of_continuous_optimal_sin_pos` and `lemma4_repaired`
  (`ParamCompleteness.lean`) prove full completeness for all interior states $(r_c, \sigma_c, t_g)$
  with `IsPolarFeasible r_c σ_c t_g` and $r_c < t_g$ (strengthening $t_g \le T(\alpha, \beta)$
  to strict $t_g < T(\alpha, \beta)$ whenever $0 < \sigma_c$), using $\beta$-reflection antisymmetry
  (`paramD_neg_beta`) to establish $p_y' > 0$.

---

### 2. Formally Refuted Claim and Dependent Procedure

#### 2.1 Lemma 5 (Eq. (19), `main.tex:416–425`; Appendix B, `main.tex:937`)
- **Paper text**: Lemma 5 claims that for every $(\alpha, \beta) \in \Lambda = (0, +\infty) \times [0, \pi]$
  and every $t \in [0, T(\alpha, \beta)]$, the state $(R(t, \alpha, \beta), \Sigma(t, \alpha, \beta), t)$
  belongs to $\mathcal{F}_P$ and $C(R(t, \alpha, \beta), \Sigma(t, \alpha, \beta), t) = U(t, \alpha, \beta)$
  (i.e., the reversed parameterized trajectory on $[0, t]$ is globally optimal; `main.tex:937`).
- **Why the claim fails**: The stopping condition $T(\alpha, \beta) = \inf \{t > 0 \mid R(t, \alpha, \beta) > 0 \wedge \cos \Sigma(t, \alpha, \beta) = 1\}$
  excludes only forward collinearity $\cos \Sigma = +1$ ($\Sigma = 0$). It fails to exclude backward
  collinearity $\cos \Sigma = -1$ ($\Sigma = \pi$), repeated returns to the target origin $R = 0$,
  or periodic loops whose control cost exceeds cheaper feasible trajectories.
- **Formal refutations (`ParamRefutation.lean`, under standard Lean axioms)**:
  1. **Look-angle reversal (`lemma5_refuted_pi_sixth_nonoptimal`)**: At $\alpha = 1$,
     $\beta = \pi / 6$, and $s_1 = \mathrm{halfPeriod}(1, \pi/6)$, we have $0 < s_1 < T(1, \pi/6)$
     and $(R(s_1), \Sigma(s_1), s_1)$ is strictly interior in `IsPolarFeasible` ($0 < R < s_1$,
     $\Sigma \in (0, \pi)$), yet $\cos \Sigma(t^*, 1, \pi/6) = -1$ at an interior time
     $t^* \in (0, s_1)$ (`exists_paramCosSigma_eq_neg_one_one_pi_div_six`). By `lemma1_repaired`,
     the reversed parameterized extremal is not optimal.
  2. **Origin hit on figure-8 (`lemma5_refuted_figure8_zero_radius`)**: There exists
     $\beta^* \in (\pi/6, \pi/2)$ at $\alpha = 1$ with $T(1, \beta^*) = \top$ and
     $0 < s_1 = \mathrm{halfPeriod}(1, \beta^*) < T(1, \beta^*)$, yet $R(s_1, 1, \beta^*) = 0$,
     violating $0 < r_c$ in $\mathcal{F}_P$.
  3. **Circle comparison on figure-8 (`lemma5_refuted_figure8_circle_comparison`)**: For the same
     $\beta^*$ at $t_2 = \frac{5}{2} s_1$, we have $0 < t_2 < T(1, \beta^*) = \top$,
     $0 < R(t_2) < t_2$, $\Sigma(t_2) \in (0, \pi)$, and $(R(t_2), \Sigma(t_2), t_2) \in \mathcal{F}_P$,
     yet replacing the full $2 s_1$-duration figure-8 loop at $(0, 0, 0)$ by a constant-turn $2\pi$
     circle of angular rate $\pi / s_1$ yields a strictly smaller control effort (via Cauchy–Schwarz,
     using $2\pi - 2\beta^* > \pi$), so the reversed parameterized extremal is strictly suboptimal.
  4. **Literal disproof and non-vacuity**: `lemma5_literal_disproof` proves the explicit negation of
     Lemma 5 on $[0, T]$, both strict-interior $(0, T)$ variants, and single-valued $C$, while
     `standing_hypotheses_nonvacuous` proves joint non-vacuity of the standing and local hypotheses.

#### 2.2 Omitted Downstream Result: Procedure 1 (`main.tex:469–493`, `144`, `741`)
- Procedure 1 propagates $(X, Y, \Theta)$ for $t \in [0, \min\{\bar{T}, T(\alpha, \beta)\}]$ over a
  grid $(\alpha, \beta)$ to assemble a dataset $\mathcal{D}$ of optimal control samples, relying
  directly on Lemma 5 (`main.tex:444–451`, `144`, `741`) to guarantee that every propagated sample
  in $\mathcal{D}$ corresponds to a globally optimal solution. Because Lemma 5 fails even on the
  strict interior $(0, T(\alpha, \beta))$, Procedure 1 does not generate exclusively globally optimal
  samples as claimed and is omitted from the formalization.
