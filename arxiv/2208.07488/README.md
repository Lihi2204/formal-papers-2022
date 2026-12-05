# Formalization of *Kinodynamic Control Systems and Discontinuities in Clearance* (`arXiv:2208.07488v1`)

Lean 4 (`v4.36.0`, `module` system) formalization of **Niles Armstrong, Jory Denny, and Jeremy LeCrone**, *Kinodynamic Control Systems and Discontinuities in Clearance* (`arXiv:2208.07488v1`, published in *SIAM Journal on Control and Optimization*, 2023).

## Formalization Notes

This section records mathematical inaccuracies identified in the compiled source preprint
`DiscontinuousClearance_ArxivVersion_Aug15_2022.tex` (`arXiv:2208.07488v1`, *Kinodynamic Control Systems and Discontinuities in Clearance*, Niles Armstrong, Jory Denny, and Jeremy LeCrone), together with compiling genuine-carrier counterexamples and verified repairs formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `Papers/arxiv_2208_07488/`.

### Summary

1. **Hausdorff continuity of reachable sets (Proposition 2.3(a), L409–410)**
   - **Original claim**: With positive running cost ($\psi(x, v) > 0$), the reachable-set maps $\rho \mapsto \mathcal{R}_\rho(x_0)$ and $\rho \mapsto \mathcal{F}_\rho(x_0)$ are continuous with respect to the Hausdorff metric (Proposition 2.3(a)).
   - **Mathematical issue**: Mere strict positivity $0 < \psi$ without a uniform positive lower bound $0 < \psi_{\min} \le \psi$ allows $\psi(x, v) = e^{-x}$ to decay so fast along unconstrained unit-speed rays in $\mathbb{R}$ that the total integral cost stays below $1$ as $t \to \infty$, yielding `hausdorffEDist (forwardReach err1F ∅ err1Psi 0 ρ) (forwardReach err1F ∅ err1Psi 0 1) = ⊤` for every $\rho \in (0, 1)$, so Hausdorff continuity fails.
   - **Counterexample**: `erratum1_forwardReach_hausdorffEDist_eq_top` in `Papers/arxiv_2208_07488/ErrataCounterexamples.lean` (`err1F`, `err1Psi`).
   - **Formalization**: Require a uniformly positive running cost (`HasUnifPosRunningCost ψ`), yielding boundedness (`forwardReach_bounded`, `reverseReach_bounded`), local Lipschitzness (`hausdorffEDist_forwardReach_le`, `hausdorffDist_forwardReach_le`, `hausdorffEDist_reverseReach_le`, `hausdorffDist_reverseReach_le`), and Hausdorff continuity (`tendsto_hausdorffEDist_forwardReach`, `tendsto_hausdorffDist_forwardReach`, `tendsto_hausdorffEDist_reverseReach`, `tendsto_hausdorffDist_reverseReach`) in `Papers/arxiv_2208_07488/CostProperties.lean`.

2. **Cost lower semicontinuity and equality under uniform convergence (Proposition 2.3(b)–(c), L412–420)**
   - **Original claim**: Proposition 2.3(b) asserts $c_{\pi_k} \to c_{\pi_0}$ under uniform convergence $\pi_k \to \pi_0$ in generality, and Proposition 2.3(c) asserts attainment of `costDist` and `clearance` without explicitly requiring velocity convexity of $\psi$.
   - **Mathematical issue**:
     - (2a) Without convexity of $v \mapsto \psi(x, v)$ (using `err2Psi (x, v) = 1 + x_0^2 + 1 / (1 + v_0^2)`), oscillating sawtooth trajectories converge uniformly to $t \mapsto (0, t)$ while their costs converge to $3/2$, strictly below every admissible trajectory cost, so no minimizer exists (`erratum2_nonconvex_no_minimizer`).
     - (2b) Even when $v \mapsto \psi(x, v)$ is convex (`HasConvexVelRunningCost ψ`) and uniformly positive, if $\psi$ depends nontrivially on velocity (e.g. `err2ConvPsi (x, v) = 1 + v_0^2 / (1 + x_0^2)`), oscillating sawtooth trajectories have $c_{\pi_k} \to 2$ while the limit curve $t \mapsto (0, t)$ has $c_{\pi_0} = 1 < 2$, and no admissible trajectory from $(0, 0)$ to $(0, 1)$ attains cost $2$ (`erratum2_convexVel_limit_not_attained`).
   - **Counterexamples**: `erratum2_nonconvex_no_minimizer` and `erratum2_convexVel_limit_not_attained` in `Papers/arxiv_2208_07488/ErrataCounterexamples.lean`.
   - **Formalization**: Formalize Tonelli weak-$L^2$ lower semicontinuity ($c_{\pi_0} \le \lim c_{\pi_k}$) under `HasConvexVelRunningCost ψ` (`exists_isAdmissibleTraj_cost_le_of_tendsto`), which suffices for attainment (`exists_optimal_isAdmissibleTraj`), and prove exact cost convergence ($c_{\pi_0} = \lim c_{\pi_k}$) under `IsStateOnlyRunningCost ψ` (`exists_isAdmissibleTraj_cost_eq_of_tendsto`) in `Papers/arxiv_2208_07488/CostCompactness.lean`.

3. **Hausdorff local Lipschitz regularity of forward reachable and attainable sets (Proposition 2.3(d), L422–429)**
   - **Original claim**: $x \mapsto \mathcal{F}_\rho(x)$ and $x \mapsto \mathcal{A}_\rho(x)$ are locally Lipschitz in $x$ with respect to the Hausdorff metric under **(SH1)–(SH3)** and continuous $\psi > 0$, stated without restricting to `Xobst = ∅` or requiring uniform positivity and local Lipschitzness of $\psi$.
   - **Mathematical issue**:
     - (3a) In the presence of a closed obstacle (`Xobst ≠ ∅`), grazing trajectories starting at $x = 0$ can slide along a vertical obstacle boundary while trajectories from nearby points $(-r, 0)$ are blocked at height $1$, creating a fixed $1/2$ Hausdorff-distance jump even for constant $F$ and unit cost $\psi = 1$ (`erratum3_obstacle_hausdorffDist_jump`).
     - (3b) Even when `Xobst = ∅` and $\psi(x, v) = 1 + \sqrt{|x_0|}$ satisfies `IsStateOnlyRunningCost`, lack of local Lipschitzness of $\psi$ causes the Hausdorff distance between $\mathcal{F}^u_1(0)$ and $\mathcal{F}^u_1((r, 0))$ to scale as $\sqrt{r}$, violating local Lipschitzness (`erratum3_nonLipschitz_cost_counterexample`).
   - **Counterexamples**: `erratum3_obstacle_hausdorffDist_jump` and `erratum3_nonLipschitz_cost_counterexample` in `Papers/arxiv_2208_07488/ErrataClearance.lean`.
   - **Formalization**: Prove Hausdorff local Lipschitz regularity (`hausdorffEDist_forwardReachUnconstrained_le`, `hausdorffDist_forwardReachUnconstrained_le`, `hausdorffEDist_forwardAttainableUnconstrained_le`, `hausdorffDist_forwardAttainableUnconstrained_le`, `forwardReachUnconstrained_lipschitz_unitCost`, `forwardAttainableUnconstrained_lipschitz_unitCost`) for the unconstrained case (`Xobst = ∅`) with `HasUnifPosRunningCost ψ`, locally Lipschitz $\psi$ on compacts, and **(SH3)** (via Filippov's perturbation estimate in `PaperLib/Analysis/ODE/FilippovPerturbation.lean`), in `Papers/arxiv_2208_07488/CostProperties.lean`.

4. **Norm derivative constant in Direct Propagation (Proposition 3.2, L513)**
   - **Original claim**: The radial norm derivative along $\pi(s)$ for $s \in [0, t_\star]$ satisfies $\frac{d}{ds}\|x_\star - \pi(s)\| \le -h_F(x, x_\star - x) / r_\star$.
   - **Mathematical issue**: On $B_R(x)$ with $R < r_\star$, the proof shows $\frac{d}{ds}\|x_\star - \pi(s)\|^2 \le -h_F(x, x_\star - x)$, while $\|x_\star - \pi(s)\| \le r_\star + R < 2 r_\star$, yielding $-h_F(x, x_\star - x) / (2 \|x_\star - \pi(s)\|) \le -h_F(x, x_\star - x) / (4 r_\star)$. With constant velocity $F \equiv \{(1, 1)\}$ and $x_\star = (1, 0)$ ($r_\star = 1$, $h_F = 1$), $\frac{d}{ds}\|(1, 0) - (s, s)\| = (2s - 1)/\sqrt{1 - 2s + 2s^2} > -1$ on $(0, 1/2)$ for every $t_\star > 0$.
   - **Counterexample**: `erratum4_directPropagation_counterexample` in `Papers/arxiv_2208_07488/ErrataClearance.lean`.
   - **Formalization**: Formalize both the squared-norm derivative bound `directPropagation_deriv_sq` and the sharp norm bound `-minimalHamiltonian F x (xStar - x) / (4 * rStar)` in `directPropagation_deriv_norm` (`Papers/arxiv_2208_07488/PositiveHamiltonian.lean`).

5. **Ambient dimension $\ge 2$ in Persistent Boundary and Isolated Obstacles (Theorem 3.5, L654–666 & Example 5.14(a), L1502–1519)**
   - **Original claim**: Stated over general ambient Euclidean space $\mathbb{R}^n$ without explicitly assuming $n \ge 2$ that the connectedness argument for $B_r(x) \setminus \{x\}$ requires.
   - **Mathematical issue**: In $\mathbb{R}^1$ with $F \equiv \{1\}$ and $\psi \equiv 1$, for Theorem 3.5 (`Xobst = ∅`, $x = 0$, $\xi = 1$) all hypotheses hold yet $(\partial\mathcal{R}_\rho(0) \cap \partial\mathcal{R}_\mu(0) \cap B_r(0)) \setminus \{0\} = \emptyset$ for every $\mu \in (0, \rho)$; and for Example 5.14(a) (`Xobst = {0}`), the wave envelope $\mathcal{E}$ is empty and $y_0 = 0$ is not an envelope generator (`erratum5_persistentBoundary_counterexample`, `erratum5_isolated_1d_not_isEnvelopeGenerator`).
   - **Counterexamples**: `erratum5_persistentBoundary_counterexample` and `erratum5_isolated_1d_not_isEnvelopeGenerator` in `Papers/arxiv_2208_07488/ErrataClearance.lean`.
   - **Formalization**: Add the explicit hypothesis `2 ≤ Module.finrank ℝ E` to `persistentBoundary`, `exists_persistent_boundary_reverseReach`, `exists_persistent_boundary_forwardReach` (`Papers/arxiv_2208_07488/PositiveHamiltonian.lean`), and `isEnvelopeGenerator_of_isolated_obstacle` (`Papers/arxiv_2208_07488/ExamplesGalaga.lean`), matching `TauCeti.isConnected_ball_sdiff_singleton`.

6. **Slanted Wall clearance and witness evaluation (Example 4.3, L833–844)**
   - **Original claim**: At $z = (-1/2, 2)$ in the Slanted Wall configuration (Example 4.3, wall $x_2 = -2 x_1 - 2$), the paper states $\mathrm{clr}(z) = 5$ and $d_c((-1/2, -1), z) = 3 < \mathrm{clr}(z) - \mathrm{clr}(x)$ (Equation (4.3)).
   - **Mathematical issue**: With the sloped wall $x_2 = -2 x_1 - 2$ (`p 1 = -2 * p 0 - 2`), the leftward boundary trajectory $u = -1$ from $z = (-1/2, 2)$ hits $(-7/2, 5)$ on $x_2 = -2 x_1 - 2$ at time $T = 2(-1/2) + 2 + 2 = 3$, whereas $z_0 + 1 = 1/2$ is only the smaller branch of $\max(z_0 + 1, 2 z_0 + z_1 + 2)$, so in fact $\mathrm{clr}((-1/2, 2)) = \max(-1/2 + 1, 2(-1/2) + 2 + 2) = 3 \ne 5$ and $d_c((-1/2, -1), z) = 3 \not< 3 - 1/2 = 5/2$.
   - **Counterexample**: `erratum6_galagaSloped_clearance_z` in `Papers/arxiv_2208_07488/ErrataClearance.lean`.
   - **Formalization**: Using the point $z' = (1/2, 2)$ gives $\mathrm{clr}(z') = 5$ and $d_c(x, z') = 3 < 5 - 1/2$, formalized as `galagaSloped_clearance_z'` and `galagaSloped_notLipschitz` in `Papers/arxiv_2208_07488/IntrinsicClearance.lean`.

7. **Free-space restriction in Wave Sets and `rhoMin` (Definition 5.1, L964 & Remark 5.2(c), L991)**
   - **Original claim**: Definition 5.1 writes $\mathcal{W}_\rho = \bigcup_{y \in \partial\mathcal{X}_{\text{obst}}} \mathcal{R}_\rho(y)$ without intersecting with $\mathcal{X}_{\text{free}}$ (even though Remark 5.2(a)–(b) treats $\mathcal{W}_\rho \subseteq \mathcal{X}_{\text{free}}$), and Remark 5.2(c) states $\rho_{\min}(x) = \mathrm{clr}(x)$ globally without restricting to $x \in \mathcal{X}_{\text{free}}$.
   - **Mathematical issue**: On $\mathbb{R}^1$ with $F \equiv \{1\}$ and $\mathcal{X}_{\text{obst}} = (-\infty, 0]$, the boundary point $0 \in \partial\mathcal{X}_{\text{obst}}$ lies in $\mathcal{R}_1(0)$ (hence in the unrestricted union) while $0 \notin \mathcal{X}_{\text{free}}$, and $\mathcal{W}_\rho = \emptyset$ yields $\mathrm{clr}(0) = 0$ yet $\rho_{\min}(0) = \top \ne 0$.
   - **Counterexamples**: `erratum7_waveSet_counterexample` and `erratum7_rhoMin_ne_clearance` in `Papers/arxiv_2208_07488/ErrataClearance.lean`.
   - **Formalization**: Define `waveSet` on `freeSpace Xobst` (`waveSet_eq_iUnion_reverseReach_inter_freeSpace`) and prove `rhoMin_eq_clearance` on `x ∈ freeSpace Xobst` in `Papers/arxiv_2208_07488/WaveEnvelope.lean`.

8. **Starting point $x(v)$ in 3D Generalized Galaga (Example 5.9(b), L1223–1228)**
   - **Original claim**: Starting from $x(v) = (-1/2, -(1 + 2v)/4, v + 1/2)$, the paper claims $\pi(1/2) = (-1, 0, v) = y_0$ and $y_0 \in \mathrm{wit}(x(v))$.
   - **Mathematical issue**: Evaluating the paper's explicit trajectory $\pi_{\text{orig}}(t) = x(v) + (-t, vt + t/2 - t^2/2, -t)$ at $t = 1/2$ yields $\pi_{\text{orig}}(1/2) = (-1, -1/8, v) \ne (-1, 0, v)$ (an arithmetic factor of $1/4$ vs $1/8$ in the $(1 + 2v)$ term), and in fact every admissible trajectory from $x_{\text{orig}}(v)$ to $y_0$ takes time at least $1/2 + \min(1, 1/(8(v + 1))) > 1/2$.
   - **Counterexample**: `erratum8_modGalaga_original_x_miss` in `Papers/arxiv_2208_07488/ErrataClearance.lean`.
   - **Formalization**: Replacing $x(v)$ by $x'(v) = (-1/2, -(1 + 4v)/8, v + 1/2)$ restores $\pi(1/2) = (-1, 0, v) = y_0$, $\mathrm{clr}(x'(v)) = 1/2$, $y_0 \in \mathrm{wit}(x'(v))$, and $x'(v) \in \mathcal{E}$, formalized in `modGalaga_x_clearance`, `modGalaga_x_mem_witnessSet`, `modGalaga_x_mem_waveEnvelope`, and `modGalaga_isEnvelopeGenerator` (`Papers/arxiv_2208_07488/ExamplesGalaga.lean`).

9. **Non-convex velocity set in Horizontal Motion (Example 5.14(c), L1635–1637)**
   - **Original claim**: Uses the upper-semicircle velocity set $F(x) = \{(\cos u, \sin u) \mid u \in [0, \pi]\}$ (`horzF`) under the standing assumptions.
   - **Mathematical issue**: Because $(1, 0), (-1, 0) \in F(x)$ while $(0, 0) \notin F(x)$, $F(x)$ is not convex, so **(SH1)** (`StandingHypotheses`) fails for `horzF`.
   - **Counterexample**: `horzF_not_standingHypotheses` (`Papers/arxiv_2208_07488/ExamplesHorizontal.lean`) and `erratum9_horzF_not_standingHypotheses` (`Papers/arxiv_2208_07488/ErrataClearance.lean`).
   - **Formalization**: Passing to the convex hull `horzConvF x = {v | ‖v‖ ≤ 1 ∧ 0 ≤ v₁}` (`convexHull ℝ (horzF x)`) satisfies `StandingHypotheses horzConvF` (`horzConv_standingHypotheses`) while preserving the exact clearance formula (`horzConv_clearance_eq`), the envelope generator property at $y_0 = (0, 0)$ (`horzConv_isEnvelopeGenerator`), and the failure of **(H1)** at $0$ (`horzConv_not_envGenH1`) in `Papers/arxiv_2208_07488/ExamplesHorizontal.lean`.

10. **Finite-clearance requirement in No-Witness Star Ball (Lemma 5.10, L1311–1314)**
    - **Original claim**: Assuming **(H1)(b)** ($B_{r^\star}(y^\star) \cap \partial\mathcal{X}_{\mathrm{obst}} \subseteq \mathcal{S}$) and $x \in \mathcal{X}_{\mathrm{free}}$, Lemma 5.10 asserts unconditionally that $\mathrm{wit}(x) \cap B_{r^\star}(y^\star) = \emptyset$.
    - **Mathematical issue**: Under Definition 2.2(e) ($\mathrm{wit}(x) = \{y \in \partial\mathcal{X}_{\mathrm{obst}} \mid d_c(x, y) = \mathrm{clr}(x)\}$), whenever $\mathrm{clr}(x) = \infty$, every $y \in \partial\mathcal{X}_{\mathrm{obst}}$ satisfies $d_c(x, y) = \infty = \mathrm{clr}(x)$ and therefore lies in $\mathrm{wit}(x)$. In $\mathbb{R}^2$ with $F \equiv \{(0, 1)\}$, $\mathcal{X}_{\mathrm{obst}} = \{p \mid 0 \le p_2 \le 1\}$, $\psi \equiv 1$, $y_0 = (0, 1)$, $\xi = (3, 4)$, and $r^\star = 1$ (so $y^\star = (3/5, 9/5)$), **(H1)** holds at $y_0$, yet $x = (0, 2) \in \mathcal{X}_{\mathrm{free}}$ has $\mathrm{clr}(x) = \infty$ and $y = (3/5, 1) \in \mathrm{wit}(x) \cap B_1(y^\star)$.
    - **Counterexample**: `erratum10_noWitnessesInStarBall_infinite_clearance` (`err3F`, `err10Obst`) in `Papers/arxiv_2208_07488/ErrataClearance.lean`.
    - **Formalization**: Add the finiteness guard `hclr : clearance F Xobst ψ x < ⊤` in `not_mem_witnessSet_of_mem_shelfSet`, `witnessSet_inter_ball_eq_empty_of_subset_shelfSet`, and `witnessSet_inter_starBall_eq_empty_of_envGenH1At` (`Papers/arxiv_2208_07488/EnvelopeGenerators.lean`); this hypothesis is satisfied automatically in downstream applications to $x \in \mathcal{E}$ such as Theorem 5.12.

## Source & Attribution

- **Title**: *Kinodynamic Control Systems and Discontinuities in Clearance*
- **Author(s)**: Niles Armstrong, Jory Denny, Jeremy LeCrone
- **Copyright**: Copyright © 2023 Niles Armstrong, Jory Denny, Jeremy LeCrone (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.07488 (`arXiv:2208.07488v1`); DOI: https://doi.org/10.1137/22m1516221; SIAM Journal on Control and Optimization
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all definitions, standing hypotheses, propositions, lemmas, theorems, corollaries, remarks, and mathematical examples from `arXiv:2208.07488v1` (Section 2 through Section 5, plus amended statements and compiling counterexamples in [Formalization Notes](#formalization-notes)). Numerical trajectory/obstacle illustrations (Figures 1–6) and computational remarks outside formal theorems are reflected via their mathematical examples.

## Module Architecture

### Paper-Independent Foundation (`PaperLib/Analysis/ODE/`)

- `PaperLib/Analysis/ODE/TonelliSemicontinuity.lean`: Time-reversal symmetry, varying-horizon sequential compactness for autonomous differential inclusions, weak-$L^2$ convex closure, and Tonelli weak-$L^2$ lower semicontinuity of integral cost functionals convex in velocity (plus an oscillatory non-convex sharpness witness).
- `PaperLib/Analysis/ODE/FilippovPerturbation.lean`: Filippov's perturbation and relaxation estimate for locally Lipschitz Marchaud differential inclusions via Euler–Hilbert projection, Grönwall estimates, and Arzelà–Ascoli compactness (with active witness and sharpness lemmas).

### Paper Formalization (`Papers/arxiv_2208_07488/`)

- `Papers/arxiv_2208_07488.lean`: Root umbrella module re-exporting all modules under `namespace Papers.arxiv_2208_07488`.
- `Papers/arxiv_2208_07488/Defs.lean`: Standing hypotheses **(SH1)**–**(SH3)** (`StandingHypotheses`, Assumption 2.1), running cost classes (`HasPosRunningCost`, `HasUnifPosRunningCost`, `HasConvexVelRunningCost`, `IsStateOnlyRunningCost`), minimal Hamiltonian (`minimalHamiltonian`), unconstrained/admissible trajectories (`IsUnconstrainedTraj`, `IsAdmissibleTraj`), trajectory cost, quasi-metric cost distance (`costDist`, Definition 2.2), reachability sets (`forwardReach`, `reverseReach`, `costBall`), intrinsic clearance (`clearance`, `witnessSet`), waves and wave envelope (`waveSet`, `rhoMin`, `rhoMax`, `waveEnvelope`, Definition 5.1), shelf/cliff sets (Equations (5.3)–(5.4)), and envelope generator criteria (`IsEnvelopeGenerator`, `EnvGenH1`, `EnvGenH2`, Definition 5.8).
- `Papers/arxiv_2208_07488/TrajectoryAPI.lean`: Restriction, time-shift, concatenation, Grönwall growth, time bounds from uniformly positive cost, and full quasi-metric API (`costDist_eq_zero_iff`, `costDist_triangle`).
- `Papers/arxiv_2208_07488/CostCompactness.lean`: Sequential compactness, Tonelli cost semicontinuity (Proposition 2.3(b)), attainment of `costDist` and `clearance` (Proposition 2.3(c)), lower semicontinuity of `costDist` and `clearance`, and closedness/closure results (Proposition 2.3(e)).
- `Papers/arxiv_2208_07488/CostProperties.lean`: Boundedness and Hausdorff continuity/local Lipschitz regularity (Proposition 2.3(a),(d)) using Filippov's perturbation estimate, plus perturbation cost bounds.
- `Papers/arxiv_2208_07488/PositiveHamiltonian.lean`: Section 3 positive-Hamiltonian consequences: `minimalHamiltonian_pos_nhd` (Proposition 3.1), `directPropagation_deriv_norm` (Proposition 3.2), `uniformPenetration` (Lemma 3.3), `smallTimeLocalNonReturnability` (Lemma 3.4), and `persistentBoundary` (Theorem 3.5 for `2 ≤ Module.finrank ℝ E`).
- `Papers/arxiv_2208_07488/IntrinsicClearance.lean`: Section 4 intrinsic clearance results: clearance distance bound (Proposition 4.1), trajectory monotonicity (Theorem 4.4), Principle of Optimality (Lemma 4.5), and the Galaga Corner Passage / Slanted Wall examples (Example 4.3, Remark 4.2).
- `Papers/arxiv_2208_07488/WaveEnvelope.lean`: Section 5.1 wave-set union representation (Definition 5.1), interior/boundary wave characterizations (Remark 5.2(a)–(c)), continuity iff off-envelope (Theorem 5.3), jump discontinuities (Corollary 5.4), and persistence along optimal trajectories (Theorem 5.5).
- `Papers/arxiv_2208_07488/EnvelopeGenerators.lean`: Sections 5.2–5.3 shelf/cliff discontinuities (Propositions 5.6–5.7), witness-free star balls (Lemma 5.10), `(H1)` discontinuity (Proposition 5.11), the Envelope Generator Theorem (Theorem 5.12), and the target-ball remark (Remark 5.13).
- `Papers/arxiv_2208_07488/ExamplesGalaga.lean`: Galaga sharp corner (Example 5.9(a)), 3D Generalized Galaga (Example 5.9(b)), and isolated obstacle point in dimension $\ge 2$ (Example 5.14(a)).
- `Papers/arxiv_2208_07488/ExamplesHorizontal.lean`: Horizontal motion converse counterexample showing an envelope generator where `(H1)` fails (Example 5.14(c)), together with its convexification (`horzConvF`).
- `Papers/arxiv_2208_07488/ExamplesDubins.lean`: Dubins' car sharp corner example (Example 5.14(b)) on `ℝ² × ℝ` covering `ℝ² × ℝ/2πℤ` (`Real.Angle`), proving the exact if-and-only-if envelope-generator characterization across initial orientations $\theta \in [-\pi, \pi]$.
- `Papers/arxiv_2208_07488/ErrataCounterexamples.lean`: Genuine-carrier disproofs for Formalization Notes 1–2 (Proposition 2.3(a)–(c)).
- `Papers/arxiv_2208_07488/ErrataClearance.lean`: Genuine-carrier disproofs for Formalization Notes 3–10 (Proposition 2.3(d), Proposition 3.2, Theorem 3.5, Example 4.3, Definition 5.1, Remark 5.2(c), Example 5.9(b), Lemma 5.10, Example 5.14(a), Example 5.14(c)).
- [Formalization Notes](#formalization-notes): Detailed record of Notes 1–10 documenting discrepancies in `arXiv:2208.07488v1` and their sharp verified repairs.
