# Formalization of `arXiv:2204.08980v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Optimal Control for Kinematic Bicycle Model with Continuous-time Safety Guarantees: A Sequential Second-order Cone Programming Approach* by Victor Freire and Xiangru Xu, proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms, zero `sorry`s, and zero external megatheorems.

## Formalization Notes

The following discrepancies and formalization adjustments relative to the compiled text of Victor Freire and Xiangru Xu, *Optimal Control for Kinematic Bicycle Model with Continuous-time Safety Guarantees: A Sequential Second-order Cone Programming Approach* (`arXiv:2204.08980v1`, `main.tex`), were identified during formalization. Each of the four source discrepancies has its literal printed form refuted by a compiling counterexample on genuine $C^2$ carriers in [`ErrataCounterexamples.lean`](Papers/arxiv_2204_08980/ErrataCounterexamples.lean) and is resolved in the main development under standard Lean axioms.

### 1. Missing Derivative Prime and Forward-Speed Sign in Lemma 3 and Related Formulas

* **Source location (`arXiv:2204.08980v1`)**: `main.tex:522` (Lemma 3, Eq. (16)), `main.tex:807` ($f_i$ in `(TIME-SOCP)`), `main.tex:831` (proof of Proposition 5), and `main.tex:900` (proof of Theorem 1).
* **Printed claim**: Equation (16) writes
  $$\dot{s}(t) \ge 0, \qquad \dot{s}(t)\|\boldsymbol{\theta}(s(t))\|_2 \le \overline{v}, \qquad \forall t \in [0, t_f],$$
  omitting the prime on $\boldsymbol{\theta}'(s(t))$. The same missing-prime typo recurs in $f_i \triangleq (\boldsymbol{\theta}'(s_i)\cdot\boldsymbol{\theta}''(s_i))/\|\boldsymbol{\theta}(s_i)\|_2$ (`main.tex:807`), in $\dot{s}(t)\|\boldsymbol{\theta}(s(t))\|_2 = v(t)$ (`main.tex:831`, proof of Proposition 5), and in $\|\boldsymbol{\theta}(s)\|_2 = \overline{v}_\theta$ (`main.tex:900`, proof of Theorem 1). In addition, when the unsigned flat speed formula $v = \|\dot{\mathbf{y}}\|_2$ from Eq. (2) (`main.tex:204`) is applied literally to Eq. (9b), $v(t) = |\dot{s}(t)|\|\boldsymbol{\theta}'(s(t))\|_2 \ge 0$ holds even when $\dot{s}(t) < 0$.
* **Counterexamples ([`erratum1_lemma3_missing_prime_and_sign`](Papers/arxiv_2204_08980/ErrataCounterexamples.lean), [`erratum1_timeSocp_fi_missing_prime`](Papers/arxiv_2204_08980/ErrataCounterexamples.lean))**:
  1. The translated path $\boldsymbol{\theta}(u) = (100 + u, 0)^T$ with $s(t) = t$ on $[0, 1]$ satisfies `paramFlatState 0 1 θ s t ∈ speedSafetySet 2` for all $t \in [0, 1]$, yet $\dot{s}(0)\|\boldsymbol{\theta}(s(0))\|_2 = 100 > 2$.
  2. The shifted path $\boldsymbol{\theta}(u) = (10(u - 1/2), 0)^T$ with $s(t) = t$ on $[0, 1]$ satisfies $\dot{s}(t) \ge 0$ and $\dot{s}(t)\|\boldsymbol{\theta}(s(t))\|_2 \le 6$ everywhere on $[0, 1]$ (vanishing at $t = 1/2$), yet has true speed $10 > 6$ at $t = 1/2$.
  3. For $\boldsymbol{\theta}(u) = (u, 0)^T$ and $s(t) = 1 - t$ on $[0, 1]$, the unsigned `rawFlatState` speed satisfies $v(t) = 1 \in [0, 2]$ everywhere even though $\dot{s}(t) = -1 < 0$.
  4. On the curved path $\boldsymbol{\theta}(u) = (100 + u + u^2, u^2)^T$ with $\|\boldsymbol{\theta}(s_i)\|_2 \ge 100 > 0$, $s(t) = t$, $N_t = 1$, $a = (0, 0)$, $b = (1, 1)$, $c = (1, 1)$, $d = (1/2, 1/2)$, and $\overline{a} = 1$, every literal `(TIME-SOCP)` constraint including the printed $|a_i \|\boldsymbol{\theta}'(s_i)\|_2 + b_i f_i| \le \overline{a}$ with $f_i = (\boldsymbol{\theta}'(s_i)\cdot\boldsymbol{\theta}''(s_i))/\|\boldsymbol{\theta}(s_i)\|_2$ holds ($1/50 \le 1$ and $\le 1/10 \le 1$), yet true normal acceleration at $t = 0$ is $2 > 1$, falsifying `accelSafetySet 1` and `IsTimeSocpFeasible`.
* **Resolution**: `Defs.lean` defines the signed longitudinal speed $\dot{s}(t)\|\boldsymbol{\theta}'(s(t))\|_2$ in `paramFlatState` and uses the tangent norm $\|\boldsymbol{\theta}'(s_i)\|_2$ in `IsTimeSocpFeasible`; `FlatnessSafety.lean` proves the sharp equivalence `lemma3_speedSafety_iff` assuming $\boldsymbol{\theta}'(s(t)) \ne 0$.

### 2. Missing Surjectivity Assumption in the Necessity Direction of Lemmas 1 and 2

* **Source location (`arXiv:2204.08980v1`)**: `main.tex:446–458` (Lemma 1, Eq. (12)) and `main.tex:480–486` (Lemma 2, Eq. (13)).
* **Printed claim**: A speed profile is defined at `main.tex:355` as a curve $s \in C^2 : [0, t_f] \to [0, 1]$, without requiring $s([0, t_f]) = [0, 1]$ (such as $s(0) = 0, s(t_f) = 1$). Both lemmas assert bidirectional equivalence between safety of the time trajectory on $[0, t_f]$ and path feasibility for all $s \in [0, 1]$.
* **Counterexamples ([`erratum2_lemma2_missing_surjectivity`](Papers/arxiv_2204_08980/ErrataCounterexamples.lean), [`erratum2_lemma1_missing_surjectivity`](Papers/arxiv_2204_08980/ErrataCounterexamples.lean))**:
  1. For $\boldsymbol{\theta}(u) = (u, 0)^T$, the strictly increasing speed profile $s(t) = t/2$ on $[0, 1]$, and the convex nonempty set $\mathcal{D} = \{\mathbf{r} : r_0 \le 3/4\}$, $\Phi(t) \in \mathcal{S}_D$ holds for all $t \in [0, 1]$, yet $\boldsymbol{\theta}(1) = (1, 0)^T \notin \mathcal{D}$.
  2. For the regular parabola $\boldsymbol{\theta}(u) = (u, 2u^2)^T$ and $s(t) = (1 + t)/2$ on $[0, 1]$ with $L = 1$ and $\overline{\gamma} = \pi/4$, the trajectory stays in $\mathcal{S}_\gamma$ for all $t \in [0, 1]$, yet the path curvature at $u = 0$ is $4 > 1 = \tan(\pi/4)/L$.
* **Resolution**: Sufficiency holds without surjectivity (`lemma1_steeringSafety_of_curvature`, `lemma2_drivableSafety_of_path`), and bidirectional equivalence holds under `Set.SurjOn s (Set.Icc 0 t_f) (Set.Icc 0 1)` (`lemma1_pathSteeringAngle_iff`, `lemma1_steeringSafety_iff`, `lemma2_drivableSafety_iff`; see Note 5 below for the nonzero speed and tangent regularity hypotheses in `lemma1_steeringSafety_iff`). In Section IV (`(SPEED-SOCP)`), surjectivity is provided automatically by the boundary conditions $s(0) = 0$ and $s(t_f) = 1$ (`isSpeedProfile_bsplineSpeed`).

### 3. Principal-Branch $\arctan$ Restriction in the Flat Heading Map (Eq. (2) and Theorem 1)

* **Source location (`arXiv:2204.08980v1`)**: `main.tex:205` (Eq. (2)) and `main.tex:890–910` (Theorem 1).
* **Printed claim**: The flat heading map Eq. (2) sets $\psi = \arctan(\dot{y}/\dot{x})$, whose values lie strictly in $(-\pi/2, \pi/2)$. Theorem 1 asserts that passing any `(PATH-SOCP)` and `(SPEED-SOCP)` solution through Eq. (2) recovers $\mathbf{x}(0) = \mathbf{x}_0$, $\mathbf{x}(t_f) = \mathbf{x}_f$, and the kinematic bicycle ODE Eq. (1).
* **Counterexample ([`erratum3_literal_arctan_westward`](Papers/arxiv_2204_08980/ErrataCounterexamples.lean))**: For the westward maneuver from $\mathbf{x}_0 = (4, 0, 1, \pi)^T$ to $\mathbf{x}_f = (0, 0, 1, \pi)^T$ with $\hat{\mathbf{r}} = (-1, 0)^T$, both `(PATH-SOCP)` and `(SPEED-SOCP)` are feasible, yet `rawFlatState` yields $\psi(0) = \arctan(0 / (-1)) = 0 \ne \pi$ and fails the bicycle ODE $\dot{x} = v \cos \psi$ because $\dot{x}(0) = -1$ whereas $v(0)\cos\psi(0) = 1$.
* **Resolution**: `Defs.lean` and `FlatnessSafety.lean` formalize the smooth rotated heading lift `rotatedHeading φ` on the half-plane $\langle \hat{\mathbf{r}}, \boldsymbol{\theta}'(s) \rangle > 0$ enforced by `(PATH-SOCP)` (`isBicycleTrajectory_paramFlat`), proving the full Theorem 1 (`theorem1_main`) for arbitrary $\hat{\mathbf{r}} = (\cos\varphi, \sin\varphi)^T$ and showing exact specialization to literal `rawFlatState`/`rawFlatInput` at $\varphi = 0$ (`theorem1_literal_arctan`).

### 4. `(TIME-SOCP)` Segment Duration Formula (`main.tex:810`)

* **Source location (`arXiv:2204.08980v1`)**: `main.tex:810` (`(TIME-SOCP)` duration recovery).
* **Printed claim**: Under piecewise-constant acceleration $2 \Delta s\, a_i = b_i - b_{i-1}$ on $[s_{i-1}, s_i)$, `main.tex:810` prints the segment duration as $\Delta t_i = (\sqrt{b_i} + \sqrt{b_{i-1}}) / a_i$, whereas integrating Eq. (20) gives
  $$\Delta t_i = \int_{s_{i-1}}^{s_i} \frac{\mathrm{d}s}{\sqrt{b_{i-1} + 2 a_i (s - s_{i-1})}} = \frac{\sqrt{b_i} - \sqrt{b_{i-1}}}{a_i} = \frac{2 \Delta s}{\sqrt{b_i} + \sqrt{b_{i-1}}}.$$
* **Counterexample ([`erratum4_timeSocp_duration_formula`](Papers/arxiv_2204_08980/ErrataCounterexamples.lean))**: On a decelerating segment with $\Delta s = 1$, $b_{i-1} = 4$, $b_i = 1$, and $a_i = -3/2$, $2\Delta s\, a_i = b_i - b_{i-1}$ holds and the exact segment duration is $2/3$, whereas $(\sqrt{1} + \sqrt{4}) / (-3/2) = -2 < 0$.
* **Resolution**: `Defs.lean` defines `timeSocpSegmentDuration` via $2 \Delta s / (\sqrt{b_i} + \sqrt{b_{i-1}})$, and `PathConvexification.lean` (`timeSocp_segment_integral_eq`) and `MainTheorem.lean` (`timeSocp_totalDuration_eq_integral`) prove exact equality with Eq. (20) (including at $a_i = 0$ and for $a_i < 0$).

### 5. Regularity and Scope Notes (Lemma 1 and Proposition 2)

* **Nonzero speed/tangent regularity in `lemma1_steeringSafety_iff` (Lemma 1)**: In Lean, real division is totalized by $a / 0 = 0$, so `steeringAngle L x u = Real.arctan (L * inputPsidot u / stateV x)` evaluates to $0$ whenever $v = 0$ (i.e., when $\dot{s}(t) = 0$ or $\boldsymbol{\theta}'(s(t)) = 0$), placing the state-input pair inside `steeringSafetySet L γBar` regardless of the geometric curvature of $\boldsymbol{\theta}$ at $s(t)$. Accordingly, while `lemma1_pathSteeringAngle_iff` establishes the bidirectional equivalence for the singularity-free curvature steering angle `pathSteeringAngle` under surjectivity `Set.SurjOn s (Set.Icc 0 t_f) (Set.Icc 0 1)` alone (and `lemma1_steeringSafety_of_curvature` proves sufficiency unconditionally without surjectivity or nonzero speed/tangent), `lemma1_steeringSafety_iff` additionally assumes $\dot{s}(t) \ne 0$ on $[0, t_f]$ and $\boldsymbol{\theta}'(u) \ne 0$ on $[0, 1]$ so that `steeringAngle` agrees pointwise with `pathSteeringAngle`.
* **Feasibility and objective-value scope of `prop_flatOpt_implies_opt` (Proposition 2)**: Proposition 2 of `main.tex` states that a solution of `(FLAT-OPT)` yields a solution of `(OPT)` and proves boundary satisfaction, safety-set membership, differential-flatness ODE satisfaction, and objective equality. Matching this proof and its role in Section IV, `prop_flatOpt_implies_opt` formalizes feasibility transfer (`IsFlatOptFeasible → IsOptFeasible`) together with pointwise Lagrange cost equality (`lagrangeCost_paramFlat_eq_norm_sq`, lifting to objective-value transfer in `optObjective_paramFlat_eq_lagrange`), rather than claiming transfer of global optimality over arbitrary trajectories of `(OPT)`.

## Source & Attribution

- **Title**: *Optimal Control for Kinematic Bicycle Model with Continuous-time Safety Guarantees: A Sequential Second-order Cone Programming Approach*
- **Author(s)**: Victor Freire, Xiangru Xu
- **Copyright**: Copyright © 2022 Victor Freire, Xiangru Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.08980 (`arXiv:2204.08980v1`); DOI: https://doi.org/10.1109/LRA.2022.3204903; arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical content**: All definitions, equations, lemmas, propositions, remarks, and theorems in Sections II–IV of `main.tex` (`arXiv:2204.08980v1`), including the kinematic bicycle dynamics (Eq. (1)), differential flatness (Eqs. (2) and (9a)–(9c)), `(OPT)` and `(FLAT-OPT)`, clamped uniform B-spline paths and speed profiles (Definitions 2–3), virtual control points and convex-hull inclusion (Definition 1, Proposition 1), Lemmas 1–4, Propositions 2–6, `(PATH-SOCP)`, `(TIME-SOCP)`, `(SPEED-SOCP)`, Remarks 2–3, and Theorem 1 (Eq. (24)).
- **Repaired source discrepancies**: Four discrepancies in the compiled text of `arXiv:2204.08980v1` are resolved with sharp hypotheses in the main theorems and refuted in their literal printed forms by compiling counterexamples in [`ErrataCounterexamples.lean`](Papers/arxiv_2204_08980/ErrataCounterexamples.lean); see `## Formalization Notes`.
- **Numerical simulation examples (Section V)**: Examples 1–3 in Section V evaluate YALMIP/MOSEK solve times and closed-loop Unreal Engine visualizations in MATLAB; those empirical solver benchmarks are outside the mathematical theorem suite. In their place, `MainTheorem.lean` constructively verifies two non-degenerate analytical trajectory witnesses satisfying all hypotheses jointly: a curved cubic B-spline lane-change inside a strict second-order cone disk (`exists_curved_soc_feasible_witness`) and a rest-to-rest quartic B-spline maneuver crossing zero-speed boundary singularities (`exists_quartic_restToRest_feasible_witness`).

## Module Architecture

### Paper Modules (`namespace Papers.arxiv_2204_08980`)

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv-2204.08980.lean`](Papers/arxiv_2204_08980/) | Root export umbrella |
| [`Defs.lean`](Papers/arxiv_2204_08980/Defs.lean) | Kinematic bicycle ODE, flat maps (`rawFlatState`, `rotatedHeading`, `paramFlatState`, `paramFlatInput`), safety sets, SOC sets (`ProperCone.secondOrderCone`), B-spline path/speed curves, `ProblemData`, `(OPT)`, `(FLAT-OPT)`, `(PATH-SOCP)`, `(TIME-SOCP)`, `(SPEED-SOCP)` |
| [`FlatnessSafety.lean`](Papers/arxiv_2204_08980/FlatnessSafety.lean) | Chain-rule identities, ODE verification (`isBicycleTrajectory_paramFlat`), Lagrange acceleration identity, Lemmas 1–4, Proposition 2 (`prop_flatOpt_implies_opt`) |
| [`PathConvexification.lean`](Papers/arxiv_2204_08980/PathConvexification.lean) | 2D and rotated SOC equivalences, `convex_socSet`, B-spline path smoothness/endpoints/bounds, Propositions 3–4, `pathSocp_consequences`, `(TIME-SOCP)` epigraph and segment-duration integral (`timeSocp_segment_integral_eq`) |
| [`SpeedConvexification.lean`](Papers/arxiv_2204_08980/SpeedConvexification.lean) | B-spline speed smoothness/endpoints/monotonicity/surjectivity, Propositions 5–6 (`accel_soc_iff`, `prop5_accelSafety_Ico`, `prop5_accelSafety_Icc`), `speedSocp_consequences` |
| [`MainTheorem.lean`](Papers/arxiv_2204_08980/MainTheorem.lean) | Safe-corridor inclusion (`prop3_safeCorridor_path_mem`), Remark 3 heuristics, `(TIME-SOCP)` total-duration integral (`timeSocp_totalDuration_eq_integral`), `theorem1_main`, `theorem1_literal_arctan`, and joint non-vacuity witnesses |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2204_08980/ErrataCounterexamples.lean) | Concrete counterexamples for the four source discrepancies documented in `## Formalization Notes` |

### Shared Reusable Dependencies (`PaperLib`)

* `PaperLib.NumericalAnalysis.Approximation.BSplineCurve` — Vector-valued B-spline curves, recursive virtual control points (`BSpline.vcp`), derivative matrices $B_r = M_{d, d-r} C_r$, and global/local convex-hull inclusion (generalizing Definition 1 and Proposition 1).
* `PaperLib.NumericalAnalysis.Approximation.BSplineSmoothness` — Continuity, exact Cox–de Boor derivatives, $C^{d-1}$ regularity, endpoint derivative interpolation, and derivative convex inclusion on clamped uniform knots.
* `PaperLib.Optimization.Conic.SecondOrderCone` — Lorentz second-order cone `ProperCone.secondOrderCone`.

## Statement Correspondence

In `arXiv:2204.08980v1` (`main.tex`), Propositions 3–6 correspond to the convex relaxations whose Lean declaration names use the prefixes `prop2_*` through `prop5_*` (because Proposition 2 is formalized as `prop_flatOpt_implies_opt`).

| Source Location (`arXiv:2204.08980v1`, `main.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Eq. (1) (kinematic bicycle model) | `bicycleDrift`, `bicycleControlMat`, `bicycleControlMap`, `bicycleRhs`, `IsBicycleTrajectory`, `steeringAngle` |
| Eqs. (2), (9a)–(9c) (flat maps and parameterization) | `rawFlatState`, `rawFlatInput`, `rotatedHeading`, `paramFlatState`, `paramFlatInput`, `isBicycleTrajectory_paramFlat` |
| Definition 1, Eq. (5) (virtual control points) | `BSpline.vcp`, `BSpline.derivMatrix`, `BSpline.vcp_eq_sum_derivMatrix`, `bsplinePathVcp`, `bsplineSpeedVcp` |
| Proposition 1 (convex-hull inclusion) | `BSpline.vcpCurve_mem_of_convex`, `BSpline.vcpCurve_mem_of_convex_local`, `BSpline.iteratedDerivWithin_clampedUniformCurve_mem_of_convex`, `BSpline.iteratedDerivWithin_clampedUniformCurve_mem_of_convex_local` |
| `(OPT)`, Eqs. (8a)–(8f) | `ProblemData`, `optObjective`, `IsOptFeasible` |
| Lemma 1, Eqs. (10), (12) | `lemma1_steeringSafety_of_curvature`, `lemma1_pathSteeringAngle_iff`, `lemma1_steeringSafety_iff` |
| Lemma 2, Eqs. (11), (13) | `lemma2_drivableSafety_of_path`, `lemma2_drivableSafety_iff` |
| Lemma 3, Eqs. (14), (16) | `lemma3_speedSafety_iff` |
| Lemma 4, Eqs. (15), (17) | `lemma4_accelSafety_iff` |
| `(FLAT-OPT)`, Proposition 2 | `IsFlatOptFeasible`, `prop_flatOpt_implies_opt`, `optObjective_paramFlat_eq_lagrange`, `lagrangeCost_paramFlat_eq_norm_sq` |
| Definitions 2–3 (B-spline path and speed profile) | `bsplinePath`, `bsplineSpeed`, `isPath_bsplinePath`, `isSpeedProfile_bsplineSpeed` |
| Proposition 3, Eqs. (18a)–(18d) | `PathSteeringCvxCond`, `prop2_pathCurvature_bound`, `prop2_steeringSafety` |
| Proposition 4, Eq. (19), Remark 2 | `PathObstacleCvxCond`, `convex_socSet`, `prop3_path_mem_of_convex`, `prop3_obstacleSafety_convex`, `prop3_obstacleSafety_soc`, `prop3_safeCorridor_path_mem` |
| `(PATH-SOCP)`, Remark 3 | `IsPathSocpFeasible`, `pathSocpObjective`, `pathSocp_consequences`, `heuristicUnitDir_norm`, `heuristicAlpha_pos` |
| `(TIME-SOCP)`, Eqs. (20)–(21) | `IsTimeSocpFeasible`, `timeSocpObjective`, `timeSocp_soc1_iff`, `timeSocp_soc2_iff`, `timeSocp_epigraph_lower_bound`, `timeSocp_segment_integral_eq`, `timeSocp_totalDuration_eq_integral` |
| Proposition 5, Eq. (22) | `SpeedBoundCvxCond`, `prop4_speedDeriv_bounds`, `prop4_speedSafety` |
| Proposition 6, Eqs. (23a)–(23c) | `AccelBoundCvxCond`, `accel_soc_iff`, `prop5_span_bounds`, `prop5_accelSafety_Ico`, `prop5_accelSafety_Icc` |
| `(SPEED-SOCP)` | `IsSpeedSocpFeasible`, `speedSocpObjective`, `speedSocp_consequences` |
| Theorem 1, Eq. (24) | `theorem1_main`, `theorem1_literal_arctan` |
