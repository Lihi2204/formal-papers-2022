# The Before, During, and After of Multi-Robot Deadlock (`arXiv:2206.01781v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Jaskaran Grover, Changliu Liu, and Katia Sycara, *"The Before, During and After of Multi-Robot Deadlock"* (`arXiv:2206.01781v1`). Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms.

## Source & Attribution

- **Title**: *The Before, During, and After of Multi-Robot Deadlock*
- **Author(s)**: Jaskaran Grover, Changliu Liu, Katia Sycara
- **Copyright**: Copyright © 2022 Jaskaran Grover, Changliu Liu, Katia Sycara (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.01781 (`arXiv:2206.01781v1`); arXiv cs.RO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Canonical Carriers

Every compiled definition, lemma, proposition, theorem, and corollary from `main.tex` (`arXiv:2206.01781v1`) is formalized inside `namespace Papers.arxiv_2206_01781` under standard Lean axioms. All statements build on canonical upstream carriers:

- `EuclideanSpace ℝ (Fin 2)` (`Mathlib.Analysis.InnerProductSpace.PiL2`) for planar robot positions, velocities, and inner-product geometry;
- `Optimization.IsQPFeasible`, `Optimization.IsQPPrimalOpt`, `Optimization.IsQPKKT`, `Optimization.exists_isQPKKT_of_isQPPrimalOpt`, and `Optimization.existsUnique_isQPPrimalOpt_of_posDef` (`PaperLib.Optimization.NonlinearProgramming.QuadraticProgram`) for the strictly convex CBF-QP control synthesis and KKT equivalence;
- `ODE.boundedLipschitzFlow` (`PaperLib.Analysis.ODE.BoundedLipschitzFlow`) and `ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici` (`PaperLib.Analysis.ODE.AutonomousFlow`), together with Mathlib's `ODE_solution_unique` (`Mathlib.Analysis.ODE.ExistUnique`), for closed-loop trajectory existence, uniqueness, and differential-inequality monotonicity;
- `SimpleGraph`, `SimpleGraph.cycleGraph`, and `SimpleGraph.pathGraph` (`Mathlib.Combinatorics.SimpleGraph.*`) for active-constraint deadlock graph enumeration;
- `MeasureTheory.volume` and `MeasureTheory.addHaar_sphere` (`Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace`) for the zero-measure theorem (`twoRobot_systemDeadlockSet_volume_zero`).

In Section 5.3, Theorem 4 (`twoRobot_systemDeadlockSet_nonempty`) holds unconditionally for arbitrary desired goals (including $\boldsymbol{p}_{d_1} = \boldsymbol{p}_{d_2}$). The proof of Theorem 5 asserts the distance-sum identity $\|\boldsymbol{p}_1 - \boldsymbol{p}_{d_1}\| + \|\boldsymbol{p}_2 - \boldsymbol{p}_{d_2}\| = D_s + D_G$ without assuming $D_G \ge D_s$; see [Formalization Notes](#formalization-notes) for the counterexample under $0 < D_G < D_s$ (`twoRobot_deadlock_dist_sum_erratum_counterexample`) and the sharp unconditional identity (`twoRobot_deadlock_dist_abs_sub_eq`), noting that Theorem 5's zero-measure statement remains unconditionally true. In Section 6, the authors present the three-phase deadlock resolution strategy for both two-robot deadlocks and three-robot Category A deadlocks (noting for Theorem 8 that the three-robot case extends the two-robot analysis). Both the two-robot Theorem 8 (`threePhase_deadlock_resolution`) and the explicit three-robot Category A resolution theorem (`threeRobot_categoryA_deadlock_resolution`) are formalized. Empirical simulation plots (Figs. 2–8 in the paper) are outside the mathematical theorem inventory.

## Module Map

| Module | Paper Sections | Highlights |
| --- | --- | --- |
| [Papers/arxiv-2206.01781.lean](Papers/arxiv_2206_01781/) | All | Top-level re-export umbrella |
| [Basic.lean](Papers/arxiv_2206_01781/Basic.lean) | §§3, 5.1 | CBF-QP formulation, safety invariance, KKT equivalence (`Optimization.IsQPKKT`), deadlock definitions, Lemmas 5.1–5.2 |
| [TwoRobotPhases.lean](Papers/arxiv_2206_01781/TwoRobotPhases.lean) | §4.1, App. A.1 | Collinear 2-robot setup, critical distances, Lemma 4.1 (Lemma A.1), Phase 1 (Lemma 4.2 / Lemma A.2), Phase 2 (Lemma 4.3 / Lemma A.3) |
| [TwoRobotBeforeDeadlock.lean](Papers/arxiv_2206_01781/TwoRobotBeforeDeadlock.lean) | §4.1, App. A.1 | Phase 3 (Lemma 4.4 / Lemma A.4), global closed-loop ODE flow, Theorem 1 (`twoRobot_theorem1`), non-vacuity |
| [TwoRobotStitching.lean](Papers/arxiv_2206_01781/TwoRobotStitching.lean) | §4.1, App. A.1 | Three-phase trajectory stitching equivalence (`twoRobot_threePhase_stitching`) under Assumption 1 |
| [ThreeRobotBeforeDeadlock.lean](Papers/arxiv_2206_01781/ThreeRobotBeforeDeadlock.lean) | §4.2, App. A.2 | Equilateral 3-robot setup, Lemmas 4.5–4.8 (Lemmas A.5–A.8), global flow, Theorem 2 (`threeRobot_theorem2`), non-vacuity |
| [DeadlockGraphs.lean](Papers/arxiv_2206_01781/DeadlockGraphs.lean) | §5.2 | Active-constraint deadlock graphs and enumeration upper/lower bounds |
| [DuringDeadlock.lean](Papers/arxiv_2206_01781/DuringDeadlock.lean) | §§5.3–5.4 | Theorems 3–5 (2-robot margin, unconditional non-emptiness, erratum counterexample & repair, zero measure), Theorems 6–7 (3-robot Category A/B & non-emptiness) |
| [AfterDeadlock.lean](Papers/arxiv_2206_01781/AfterDeadlock.lean) | §6, App. A.3 | Alignment (Assumption 4, $D_G > D_s$), Phase 2 feedback-linearization safe rotation (2 & 3 robots), Phase 3 rotated ODE & non-relapse |
| [DeadlockResolution.lean](Papers/arxiv_2206_01781/DeadlockResolution.lean) | §6, App. A.3 | Stitched Theorem 8 / Theorem 9 (`threePhase_deadlock_resolution`), 3-robot Category A resolution (`threeRobot_categoryA_deadlock_resolution`), non-vacuity |

## Result Correspondence

| Source Reference | Lean Declaration | Module |
| --- | --- | --- |
| Def. 1 (Deadlock, §§3, 5.1) | `IsRobotInDeadlock`, `IsRobotInDeadlockKKT`, `isRobotInDeadlock_iff_isRobotInDeadlockKKT`, `robotDeadlockSet`, `systemDeadlockSet` | [Basic.lean](Papers/arxiv_2206_01781/Basic.lean) |
| Safety set & CBF-QP KKT (§3) | `safetyIndex_nonneg_of_decentralized`, `isCBFQPOptimal_iff_exists_isCBFKKT`, `existsUnique_isCBFQPOptimal` | [Basic.lean](Papers/arxiv_2206_01781/Basic.lean) |
| Lemma 4.1 / Lemma A.1 (§4.1, App. A.1) | `twoRobot_lemma1_robot1`, `twoRobot_lemma1_robot2` | [TwoRobotPhases.lean](Papers/arxiv_2206_01781/TwoRobotPhases.lean) |
| Lemma 4.2 / Lemma A.2 (§4.1, App. A.1) | `twoRobot_lemma2`, `strictAntiOn_norm_relPos_twoRobotPhase1` | [TwoRobotPhases.lean](Papers/arxiv_2206_01781/TwoRobotPhases.lean) |
| Lemma 4.3 / Lemma A.3 (§4.1, App. A.1) | `twoRobot_lemma3` | [TwoRobotPhases.lean](Papers/arxiv_2206_01781/TwoRobotPhases.lean) |
| Lemma 4.4 / Lemma A.4 (§4.1, App. A.1) | `twoRobot_lemma4` | [TwoRobotBeforeDeadlock.lean](Papers/arxiv_2206_01781/TwoRobotBeforeDeadlock.lean) |
| Theorem 1 (§4.1) | `twoRobot_theorem1`, `twoRobot_theorem1_nonvacuous` | [TwoRobotBeforeDeadlock.lean](Papers/arxiv_2206_01781/TwoRobotBeforeDeadlock.lean) |
| Assumption 1 three-phase trajectory (§4.1) | `twoRobotThreePhaseConfig`, `twoRobot_threePhase_stitching` | [TwoRobotStitching.lean](Papers/arxiv_2206_01781/TwoRobotStitching.lean) |
| Lemma 4.5 / Lemma A.5 (§4.2, App. A.2) | `threeRobot_lemma5` | [ThreeRobotBeforeDeadlock.lean](Papers/arxiv_2206_01781/ThreeRobotBeforeDeadlock.lean) |
| Lemma 4.6 / Lemma A.6 (§4.2, App. A.2) | `threeRobot_lemma6` | [ThreeRobotBeforeDeadlock.lean](Papers/arxiv_2206_01781/ThreeRobotBeforeDeadlock.lean) |
| Lemma 4.7 / Lemma A.7 (§4.2, App. A.2) | `threeRobot_lemma7` | [ThreeRobotBeforeDeadlock.lean](Papers/arxiv_2206_01781/ThreeRobotBeforeDeadlock.lean) |
| Lemma 4.8 / Lemma A.8 (§4.2, App. A.2) | `threeRobot_lemma8` | [ThreeRobotBeforeDeadlock.lean](Papers/arxiv_2206_01781/ThreeRobotBeforeDeadlock.lean) |
| Theorem 2 (§4.2) | `threeRobot_theorem2`, `threeRobotClosedLoopConfig_eq_twoPhase`, `threeRobot_theorem2_nonvacuous` | [ThreeRobotBeforeDeadlock.lean](Papers/arxiv_2206_01781/ThreeRobotBeforeDeadlock.lean) |
| Lemma 5.1 (§5.1) | `activeConstraintSet_zero_nonempty`, `activeConstraintSet_zero_nonempty_of_isRobotInDeadlock` | [Basic.lean](Papers/arxiv_2206_01781/Basic.lean) |
| Lemma 5.2 (§5.2) | `mem_activeConstraintSet_zero_comm` | [Basic.lean](Papers/arxiv_2206_01781/Basic.lean) |
| Graph enumeration bounds (§5.2) | `exists_pd_mem_systemDeadlockSet_of_embedding`, `mem_realizableDeadlockGraphs_of_embedding`, `card_admissibleDeadlockGraphs_lt`, `card_realizableDeadlockGraphs_ge`, `card_admissibleDeadlockGraphs_ge` | [DeadlockGraphs.lean](Papers/arxiv_2206_01781/DeadlockGraphs.lean) |
| Theorem 3 (§5.3) | `twoRobot_safety_margin_apart` | [DuringDeadlock.lean](Papers/arxiv_2206_01781/DuringDeadlock.lean) |
| Theorem 4 (§5.3) | `twoRobot_systemDeadlockSet_nonempty` | [DuringDeadlock.lean](Papers/arxiv_2206_01781/DuringDeadlock.lean) |
| Theorem 5 (zero measure & erratum, §5.3) | `twoRobot_deadlock_dist_abs_sub_eq`, `twoRobot_deadlock_dist_sum_erratum_counterexample`, `measurableSet_twoRobot_systemDeadlockSet`, `twoRobot_systemDeadlockSet_volume_zero` | [DuringDeadlock.lean](Papers/arxiv_2206_01781/DuringDeadlock.lean) |
| Theorem 6 (§5.4) | `threeRobot_safety_margin_apart` | [DuringDeadlock.lean](Papers/arxiv_2206_01781/DuringDeadlock.lean) |
| Theorem 7 (§5.4) | `threeRobot_systemDeadlockSet_nonempty` | [DuringDeadlock.lean](Papers/arxiv_2206_01781/DuringDeadlock.lean) |
| Alignment & Phase 2/3 components (§6, App. A.3) | `twoRobot_deadlock_relPos_eq`, `not_mem_systemDeadlockSet_of_aligned`, `twoRobotRotConfig_safetyIndex`, `threeRobotRotConfig_safetyIndex`, `resPhase3Config_not_mem_systemDeadlockSet` | [AfterDeadlock.lean](Papers/arxiv_2206_01781/AfterDeadlock.lean) |
| Theorem 8 (§6) / Theorem 9 (App. A.3) | `threePhaseResConfig`, `threePhase_deadlock_resolution`, `threePhase_deadlock_resolution_nonvacuous` | [DeadlockResolution.lean](Papers/arxiv_2206_01781/DeadlockResolution.lean) |
| Three-robot Category A resolution (§6) | `threeRobot_categoryA_mem_systemDeadlockSet`, `threeRobotResConfig`, `threeRobot_categoryA_deadlock_resolution` | [DeadlockResolution.lean](Papers/arxiv_2206_01781/DeadlockResolution.lean) |

## Formalization Notes

**Paper**: Jaskaran Grover, Changliu Liu, and Katia Sycara, *"The Before, During and After of Multi-Robot Deadlock"*, `arXiv:2206.01781v1` (2022).

### Statement Discrepancies & Formalization Notes

1. **Two-robot deadlock distance-sum equation in the proof of Theorem 5 (`main.tex`, Section 5.3, lines 716–719)**:
   - **Compiled claim**: Following the candidate construction in Theorem 4, the proof of Theorem 5 asserts that whenever two robots are in deadlock, their positions satisfy
     $$\|\boldsymbol{p}_1 - \boldsymbol{p}_{d_1}\| + \|\boldsymbol{p}_2 - \boldsymbol{p}_{d_2}\| = D_s + D_G,$$
     where $D_G = \|\boldsymbol{p}_{d_2} - \boldsymbol{p}_{d_1}\|$.
   - **Discrepancy**: Section 5.3 places no lower bound on $D_G$ relative to $D_s$ (`Assumption 4`, $D_G > D_s$, is only introduced later in Appendix A.3, line 1106). Whenever $0 < D_G < D_s$, there exist valid deadlock configurations $(\boldsymbol{p}_1, \boldsymbol{p}_2) \in \mathcal{D}_{\mathrm{system}}$ where $\boldsymbol{p}_1 - \boldsymbol{p}_2$ points opposite to $\boldsymbol{p}_{d_2} - \boldsymbol{p}_{d_1}$, giving $\|\boldsymbol{p}_1 - \boldsymbol{p}_{d_1}\| + \|\boldsymbol{p}_2 - \boldsymbol{p}_{d_2}\| = D_s - D_G \neq D_s + D_G$.
   - **Compiling counterexample (`twoRobot_deadlock_dist_sum_erratum_counterexample` in `DuringDeadlock.lean`)**: For $\gamma = 1$, $D_s = 2$, $k_p = (1, 1)$, goals $\boldsymbol{p}_{d_1} = (0, 0)$ and $\boldsymbol{p}_{d_2} = (1/2, 0)$ (so $D_G = 1/2 \in (0, D_s)$), and positions $\boldsymbol{p}_1 = (-1/2, 0)$, $\boldsymbol{p}_2 = (3/2, 0)$, all deadlock conditions hold ($\|\boldsymbol{p}_1 - \boldsymbol{p}_2\| = 2 = D_s$, $\mu^*_{12} = 1/2 > 0$, $\mu^*_{21} = 1 > 0$, $\boldsymbol{p}_i \neq \boldsymbol{p}_{d_i}$), yet $\|\boldsymbol{p}_1 - \boldsymbol{p}_{d_1}\| + \|\boldsymbol{p}_2 - \boldsymbol{p}_{d_2}\| = 3/2 = D_s - D_G \neq 5/2 = D_s + D_G$.
   - **Sharp repair**: Unconditionally for all $\gamma, D_s, k_{p_1}, k_{p_2} > 0$ and $(\boldsymbol{p}_1, \boldsymbol{p}_2) \in \mathcal{D}_{\mathrm{system}}$,
     $$\bigl|\|\boldsymbol{p}_1 - \boldsymbol{p}_{d_1}\| + \|\boldsymbol{p}_2 - \boldsymbol{p}_{d_2}\| - D_s\bigr| = D_G$$
     (`twoRobot_deadlock_dist_abs_sub_eq` in `DuringDeadlock.lean`), which equals $D_s + D_G$ when $\langle\boldsymbol{p}_1 - \boldsymbol{p}_2, \boldsymbol{p}_{d_2} - \boldsymbol{p}_{d_1}\rangle \ge 0$ (in particular, automatically whenever $D_s \le D_G$, as proved in `twoRobot_deadlock_collinear_and_dist_eq`) and equals $D_s - D_G$ when $\langle\boldsymbol{p}_1 - \boldsymbol{p}_2, \boldsymbol{p}_{d_2} - \boldsymbol{p}_{d_1}\rangle \le 0$. Theorem 5's statement itself (Borel measurability and zero Lebesgue measure of $\mathcal{D}_{\mathrm{system}}$) holds unconditionally and is proved in `twoRobot_systemDeadlockSet_volume_zero`.

2. **Explicit first-activation hypothesis `hβ_ta` in Lemma 4.3 / Lemma A.3 (`twoRobot_lemma3`) and `twoRobot_threePhase_stitching`**:
   - **Context**: In the proof of Lemma 4.3 / Lemma A.3 (`main.tex`), the authors assume WLOG that robot 1's constraint activates first at $t_a$, i.e., $\beta^2_+(t_a) < \beta^1_+(t_a)$. This ordering at $t = t_a$ does not follow automatically from Assumption 1 at $t = 0$ ($D_{\mathrm{init}} > \beta^1_+ > \beta^2_+$) when $k_{p_1} > k_{p_2}$.
   - **Formalization**: `twoRobot_lemma3` and `twoRobot_threePhase_stitching` make this WLOG condition explicit via the hypothesis `hβ_ta : twoRobotCritDistTime γ Ds DG₂ kp₂ ta < twoRobotCritDistTime γ Ds DG₁ kp₁ ta` (where `ta` is `twoRobotCrossingTime γ Ds Dinit DG₁ DG₂ kp₁ kp₂ DG₁ kp₁`). Note that the global closed-loop theorem `twoRobot_theorem1` establishes safety, CBF-QP optimality, and convergence to `systemDeadlockSet` unconditionally under the standing assumptions alone, without requiring Assumption 1 or `hβ_ta`.

3. **Equal-gain and symmetric Category A scope in Theorem 8 / Theorem 9 (`threePhase_deadlock_resolution` and `threeRobot_categoryA_deadlock_resolution`)**:
   - **Context**: In Section 6 and Appendix A.3, the three-phase deadlock resolution strategy uses a common proportional gain $k_p > 0$ across robots and, in the three-robot case, addresses Category A equilateral deadlock configurations (noting in Section 6 that only Category A deadlock was observed in simulations and experiments).
   - **Formalization**: `threePhase_deadlock_resolution` (two robots) uses equal proportional gains `![kp, kp]`, and `threeRobot_categoryA_deadlock_resolution` (three robots) uses equal proportional gains `![kp, kp, kp]` together with symmetric equilateral goals of circumradius $R$ satisfying $D_s < \sqrt{3} R$ and Category A initial deadlock state.
