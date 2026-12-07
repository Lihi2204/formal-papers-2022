# SympOCnet: Solving Optimal Control Problems with Applications to High-Dimensional Multiagent Path Planning Problems (`arXiv:2201.05475v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the mathematical framework, theorems, optimization loss properties, multi-agent obstacle/collision geometry, and benchmark discrepancies in Meng, Zhang, Darbon, and Karniadakis, *SympOCnet: Solving Optimal Control Problems with Applications to High-Dimensional Multiagent Path Planning Problems*.

## Source & Attribution

- **Title**: *SympOCnet: Solving Optimal Control Problems with Applications to High-Dimensional Multiagent Path Planning Problems*
- **Author(s)**: Tingwei Meng, Zhen Zhang, Jérôme Darbon, George Em Karniadakis
- **Copyright**: Copyright © 2022 Tingwei Meng, Zhen Zhang, Jérôme Darbon, George Em Karniadakis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.05475 (`arXiv:2201.05475v1`); DOI: https://doi.org/10.1137/22m1472206; SIAM Journal on Scientific Computing
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

- **Canonical carriers & upstream libraries**: Built on `Mathlib` (`EuclideanSpace`, `PiLp 2`, `Matrix.symplecticGroup`, Fréchet calculus, Bochner interval integration), `TauCeti.Geometry.Symplectic.Hamiltonian.Standard` (`TauCeti.stdSymplecticForm`, `hamiltonianVectorField`), `PaperLib.Optimization.Control.MaximumPrinciple.Basic`, and three general reusable `PaperLib` leaves (`PaperLib.Dynamics.Hamiltonian.CanonicalTransform`, `PaperLib.NumericalAnalysis.NeuralNetwork.SymplecticNetwork`, `PaperLib.Optimization.InteriorPoint.LogPenalty`).
- **Scope notes**: Empirical GPU training experiments, gradient-descent/L-BFGS convergence runs, pseudospectral quadrature post-processing runs (Section 3.2), and table timings/statistics (Sections 5.1–5.4) are experimental numerical evaluations rather than mathematical theorems; the formalization covers 100% of the paper's mathematical definitions, coordinate invariance theorem, unconstrained and state-constrained optimal control formulations, soft log-penalty indicator convergence, PINN/augmented-Lagrangian loss and multiplier KKT characterizations, offline-online multi-case separability, latent phase-space augmentation, multi-agent speed-limited Hamiltonians, obstacle/collision clearance geometry, and closed-form linear-initialization baseline checks.

## Module Map

| Module | Source section (`arXiv:2201.05475v1`) | Formalized mathematical content |
| :--- | :--- | :--- |
| [`Papers.arxiv_2201_05475`](Papers/arxiv_2201_05475/) | `main.tex` | Root umbrella importing all 7 paper modules |
| [`SymplecticBackground.lean`](Papers/arxiv_2201_05475/SymplecticBackground.lean) | Section 2 (`background.tex`), Section 5 (`numerical_simpler.tex:47`) | Coordinate $J \nabla H$ Hamiltonian ODEs, symplectic coordinate-change characterization (Theorem 2.2, citing Hairer–Lubich–Wanner Theorem VI.2.8 / Section 2.1), scalar ReLU calculus, global `gSympNetReluHomeomorph`, open non-kink phase-space sets, off-kink G-SympNet symplecticity, nontrivial ReLU witness |
| [`UnconstrainedControl.lean`](Papers/arxiv_2201_05475/UnconstrainedControl.lean) | Section 3 (`sec_unconstrained.tex`) | Admissible state-control pair vs pure-trajectory equivalence, `controlHamiltonian` and Rockafellar–Pontryagin global optimality sufficiency, position-independent Hamiltonian reduction on $[0, T]$, SympOCnet trajectories, chain rule, `sympBdLoss`, `sympResLoss`, `sympResLossDeriv`, `sympLoss`, integrable G-SympNet zero-loss synthesis, quadratic-kinetic optimality |
| [`ConstrainedControl.lean`](Papers/arxiv_2201_05475/ConstrainedControl.lean) | Section 4 (`sec_constrained.tex`) | State-constrained optimal control equivalence, `logPenalty1D`, `logPenaltyHD`, $C^2$ regularity, pointwise and trajectory-integral indicator convergence, `penalizedHamiltonian` and non-autonomous `timeDepLagHamiltonian` (Remark 1), `sympLogPenaltyLoss`, `sympQuadPenaltyLoss`, `sympAugLagLoss`, multiplier update KKT fixed-point theorem |
| [`MultiAgentDynamics.lean`](Papers/arxiv_2201_05475/MultiAgentDynamics.lean) | Section 5 (`numerical_simpler.tex`, `numerical_multidrones.tex`) | `MultiAgentSpace M d`, `multiAgentEquiv`, `multiDroneRunningCost`, `scaledMultiDroneCost`, `affineInterp` kinetic-energy lower bound, speed-limited `droneBallHamiltonian` and `multiDroneHamiltonian` ($C^1$, convex, gradient, exact `sSup`), `dronePairEquiv`, `interDroneClearance`, `minNormalizedDroneDist` |
| [`ObstacleClearance.lean`](Papers/arxiv_2201_05475/ObstacleClearance.lean) | Sections 5, 5.1–5.4 (`numerical_simpler.tex`, `numerical_uncertain.tex`, `numerical_multidrones.tex`, `numerical_3d.tex`) | `multiDroneObstacleMap`, `multiDroneConstraint`, `capsuleClearance`, `sphereClearance`, `roomCenterConstraint`, `roomBallClearance`, `boxClearance`, Euclidean `boxEuclideanClearance`, safe-zone closed-ball separation, linear-initialization benchmarks, and statement-discrepancy counterexamples |
| [`LatentAugmentation.lean`](Papers/arxiv_2201_05475/LatentAugmentation.lean) | Section 5.2 (`numerical_uncertain.tex`) | Offline-online `sympMultiCaseLoss` and `sympOnlineLoss` separability, `latentAugHamiltonian` ($C^k$ preservation, Hamiltonian ODE decoupling, affine latent evolution), `latentZeroLift` equivalence without differentiability hypotheses on $H_1$ |
| [`MultiAgentSynthesis.lean`](Papers/arxiv_2201_05475/MultiAgentSynthesis.lean) | Sections 5, 5.1–5.4 | Identification of `multiDroneHamiltonian` with `controlHamiltonian`, Euclidean transport via `multiAgentEquiv`, `multiDronePenalizedHamiltonian` ($C^1$, gradients, latent augmentation), `sympMultiCaseAugLagLoss`, joint 4-drone 2-capsule intended-domain non-vacuity witness |

## Companion `PaperLib` Modules

- `PaperLib.Dynamics.Hamiltonian.CanonicalTransform` — canonical symplectic matrix $J$, phase-space Jacobian bridges, `IsCanonicalMapOn`, `IsHamiltonianODECurveOn`, forward & converse Hairer–Lubich–Wanner Theorem VI.2.8, position-independent affine reduction, shear/scaling witnesses.
- `PaperLib.NumericalAnalysis.NeuralNetwork.SymplecticNetwork` — `gradModule` (via `NeuralNetwork.multidimAct`), `sympUp`/`sympLow` gradient shear layers and explicit inverses, `GSympLayer`, `GSympNet`, `IsAlternating`, smoothness, global symplecticity, Hamiltonian ODE invariance, `tanh` & non-symmetric sharpness witnesses.
- `PaperLib.Optimization.InteriorPoint.LogPenalty` — $C^2$ regularity of `quadLogBarrier`, `vecQuadLogBarrier` Euclidean gradients and convexity, symmetric boundary penalty lower bound, pointwise & trajectory-integral indicator convergence, non-$C^3$ & rate-sharpness witnesses.

## Formalization Notes

Three mathematical discrepancies in the compiled LaTeX source (`arXiv:2201.05475v1`) have compiling Lean 4 counterexamples and sharp repairs in `Papers/arxiv_2201_05475/ObstacleClearance.lean`:

1. **Printed linear-initialization boundary omission** (Section 5.1, `numerical_simpler.tex`, line 160): `erratum_printedLinearInit_boundary_violation`, repaired by `affineInterp`.
2. **Two-dimensional room wall clearance omitting drone radius** (Section 5.3, `numerical_multidrones.tex`, line 5): `erratum_roomCenterConstraint_wall_protrusion`, repaired by `roomBallClearance`.
3. **Three-dimensional box clearance corner non-equivalence** (Section 5, `numerical_simpler.tex`, line 32; Section 5.4, `numerical_3d.tex`, lines 24–29): `erratum_boxClearance_neg_disjoint_paper_obs1`, repaired by `boxEuclideanClearance`.

Source: `arXiv:2201.05475v1` (*"SympOCnet: Solving optimal control problems with applications to high-dimensional multi-agent path planning problems"*, Tingwei Meng, Zhen Zhang, Jérôme Darbon, George Em Karniadakis).

Each statement discrepancy documented below is demonstrated by a compiling Lean 4 counterexample satisfying the source's standing assumptions, together with its sharp repaired formulation. Minor typographical and conventions notes that do not falsify mathematical claims are listed separately in [Minor Notation & Exposition Notes](#minor-notation--exposition-notes).

---

### 1. Printed Linear Initialization Omits Initial Position $\mathbf{x}_0$

- **Compiled source location**: Section 5.1 (`numerical_simpler.tex`, line 160):
  > *"we set the initial guess of the pseudospectral method to be $\mathbf{v}(t) = \frac{\mathbf{x}_T - \mathbf{x}_0}{T}$ and $\mathbf{x}(t) = \frac{(\mathbf{x}_T - \mathbf{x}_0)t}{T}$ for any $t \in [0, T]$."*
- **Discrepancy & counterexample**: Integrating $\dot{\mathbf{x}}(t) = (\mathbf{x}_T - \mathbf{x}_0)/T$ from $\mathbf{x}(0) = \mathbf{x}_0$ requires the affine interpolation $\mathbf{x}(t) = \mathbf{x}_0 + \frac{t}{T}(\mathbf{x}_T - \mathbf{x}_0)$. With the printed formula $\mathbf{x}_{\mathrm{printed}}(t) = \frac{t}{T}(\mathbf{x}_T - \mathbf{x}_0)$, at $t = 0$ one obtains $\mathbf{x}_{\mathrm{printed}}(0) = \mathbf{0} \neq \mathbf{x}_0$ (whenever $\mathbf{x}_0 \neq \mathbf{0}$) and at $t = T = 1$ one obtains $\mathbf{x}_{\mathrm{printed}}(1) = \mathbf{x}_T - \mathbf{x}_0 \neq \mathbf{x}_T$. For the four-drone benchmark `test1InitPos = ((-2, -2), (2, -2), (2, 2), (-2, 2))` and `test1TermPos = -test1InitPos`, `x_printed 0 ≠ test1InitPos` and `x_printed 1 ≠ test1TermPos`.
- **Compiled Lean counterexample** (`Papers/arxiv_2201_05475/ObstacleClearance.lean`):
  - `Papers.arxiv_2201_05475.erratum_printedLinearInit_boundary_violation`
- **Repaired definition & benchmark lemmas** (`MultiAgentDynamics.lean`, `ObstacleClearance.lean`):
  - `Papers.arxiv_2201_05475.affineInterp x₀ xT T t := x₀ + (t / T) • (xT - x₀)` (`affineInterp_zero`, `affineInterp_self`, `kineticEnergy_affineInterp`).
  - `Papers.arxiv_2201_05475.test1_affineInterp_cost_and_collision` and `Papers.arxiv_2201_05475.test2Case6_affineInterp_cost_and_collision` confirm that `affineInterp` reproduces the exact printed benchmark energies (`64.00` in Table 2 and `60.00` in Table 4) and mid-horizon minimal constraint values (`-1.00` at $t = 1/2$ with $C_d = 1/2$).

---

### 2. Two-Dimensional Room Wall Constraint Omits Drone Radius $C_d$

- **Compiled source location**: Section 5.3 (`numerical_multidrones.tex`, lines 2–6):
  > *"we consider $M$ drones moving in a room $[-C_r, C_r]^2$ for some $C_r > 0$. ... We need to avoid the collisions among the drones as well as the collisions between drones and the walls. ... where the function $d$ is defined by $d(\mathbf{x}) = (x_1 + C_r, C_r - x_1, x_2 + C_r, C_r - x_2)$ for any $\mathbf{x} = (x_1, x_2) \in \mathbb{R}^2$."*
- **Discrepancy & counterexample**: Section 5 models each drone as a ball of radius $C_d > 0$ centered at $\mathbf{x}_i$ (`numerical_simpler.tex`, line 3), and all other obstacle clearances subtract $C_d$ so that the full drone ball clears the obstacle. By contrast, requiring $d(\mathbf{x}) \ge \mathbf{0}$ with the unshifted room formula constrains only the drone **center** $\mathbf{x} \in [-C_r, C_r]^2$ (`forall_roomCenterConstraint_nonneg_iff`), permitting the physical drone ball `Metric.ball x C_d` to intersect and extend beyond the room walls whenever a center lies within distance $C_d$ of $\pm C_r$. In the paper's Section 5.3 parameter regime ($C_r = 5$, $C_d = 0.3$), at center $\mathbf{x} = (4.9, 0)$, every component of `roomCenterConstraint 5 x` is strictly positive ($9.9, 0.1, 5, 5 > 0$), yet `Metric.ball x (3 / 10)` meets the wall $\{y : y_0 = 5\}$ and reaches $\{y : y_0 > 5\}$.
- **Compiled Lean counterexample** (`Papers/arxiv_2201_05475/ObstacleClearance.lean`):
  - `Papers.arxiv_2201_05475.erratum_roomCenterConstraint_wall_protrusion`
- **Repaired definition & theorem** (`ObstacleClearance.lean`):
  - `Papers.arxiv_2201_05475.roomBallClearance C_r C_d x := roomCenterConstraint (C_r - C_d) x`
  - `Papers.arxiv_2201_05475.forall_roomBallClearance_nonneg_iff`: for $0 < C_d$, all components of `roomBallClearance C_r C_d x` are nonnegative if and only if the open drone ball `Metric.ball x C_d` lies entirely inside $(-C_r, C_r)^2$.

---

### 3. Rectangular-Box $\ell^\infty$ Clearance Corner Non-Equivalence

- **Compiled source location**: Section 5.4 (`numerical_3d.tex`, lines 24–29; together with Section 5, `numerical_simpler.tex`, line 32: *"each function $d_j$ is defined such that $d_j(\mathbf{x}) < 0$ implies the collision of the drone whose center is at the position $\mathbf{x}$ with the $j$-th obstacle $E_j$"*):
  > *"$d_j(\mathbf{x}) = \max\{C^j_{i1} - C_d - x_i, x_i - C^j_{i2} - C_d \colon i = 1, 2, 3\}$ ... Note that $d_j(\mathbf{x}) \le 0$ if and only if $x_i \in [C^j_{i1} - C_d, C^j_{i2} + C_d]$ for each $i = 1, 2, 3$, which holds if the ball centered at $\mathbf{x}$ with radius $C_d$ intersects with the obstacle $E_j$."*
- **Discrepancy & counterexample**: While the one-way implication "open Euclidean ball intersects $E_j \implies d_j(\mathbf{x}) < 0$" is valid (`boxClearance_lt_zero_of_ball_inter_nonempty`, so $d_j(\mathbf{x}) \ge 0$ guarantees ball-box disjointness), the $\ell^\infty$-expanded box $\{x : \forall i,\, x_i \in [C^j_{i1} - C_d, C^j_{i2} + C_d]\}$ is strictly larger near corners and edges than the Euclidean Minkowski sum $E_j + B(0, C_d)$. Consequently, near a corner of $E_1 = [-1.8, 1.8] \times [-0.3, 0.3] \times [0.2, 6.8]$ with $C_d = 0.2$ (Section 5.4), at center $\mathbf{x} = (1.95, 0.45, 1)$ the squared Euclidean distance from $\mathbf{x}$ to $E_1$ is $(1.95 - 1.8)^2 + (0.45 - 0.3)^2 = 0.045 > 0.04 = C_d^2$, so `Metric.ball x (1 / 5)` is strictly disjoint from `boxObstacle bLow bHigh`, yet `boxClearance bLow bHigh (1 / 5) x = -1 / 20 < 0`. (Note: in `numerical_3d.tex` line 29, the prose carefully writes "if" rather than "if and only if", whereas the general specification in `numerical_simpler.tex` line 32 equates $d_j(\mathbf{x}) < 0$ with collision, and `boxClearance` is non-differentiable on switching hyperplanes unlike the $C^1$ squared Euclidean clearance.)
- **Compiled Lean counterexample** (`Papers/arxiv_2201_05475/ObstacleClearance.lean`):
  - `Papers.arxiv_2201_05475.erratum_boxClearance_neg_disjoint_paper_obs1`
- **Repaired definition & theorems** (`ObstacleClearance.lean`):
  - `Papers.arxiv_2201_05475.boxEuclideanClearance bLow bHigh C_d x := ‖x - boxClamp bLow bHigh x‖ ^ 2 - C_d ^ 2`
  - `Papers.arxiv_2201_05475.contDiff_one_boxEuclideanClearance` (globally $C^1$ on $\mathbb{R}^3$)
  - `Papers.arxiv_2201_05475.boxEuclideanClearance_lt_zero_iff`: for $b_{\mathrm{low}} \le b_{\mathrm{high}}$ and $C_d > 0$, `boxEuclideanClearance bLow bHigh C_d x < 0` holds **if and only if** `Metric.ball x C_d` intersects `boxObstacle bLow bHigh`.

---

### Minor Notation & Exposition Notes

The following minor notational or convention points in `arXiv:2201.05475v1` do not affect mathematical validity under the paper's context:

1. **Symplectic map definition domain** (Section 2.1, Definition 2.1, `background.tex`, lines 9–11): defines a map on an open subset $U \subseteq \mathbb{R}^{2n}$ while Eq. (1) writes $\forall \mathbf{z} \in \mathbb{R}^{2n}$ instead of $\forall \mathbf{z} \in U$. Formalized faithfully on $U$ via `Dynamics.IsCanonicalMapOn` (`CanonicalTransform.lean`, `SymplecticBackground.lean`).
2. **G-SympNet smoothness with ReLU activation** (Section 2.1, Theorem 2.2 in `background.tex`, and Section 5, `numerical_simpler.tex`, line 47): Section 2.1 assumes $C^1$ coordinate changes, whereas Section 5 instantiates G-SympNets with ReLU (`σ(t) = max t 0`), which fails differentiability at $0$. `SymplecticBackground.lean` proves `GSympNet.eval net relu` is a global homeomorphism (`gSympNetReluHomeomorph`) and is $C^1$ and symplectic on the open dense non-kink phase-space region `gSympNetNonKinkSet net`.
3. **Closed vs open time interval in control admissibility** (`sec_unconstrained.tex` line 7 vs `sec_constrained.tex` lines 5–8): unconstrained admissibility specifies $\dot{\mathbf{x}}(s) = \mathbf{v}(s) \in U$ on $(0, T)$, whereas constrained admissibility specifies $[0, T]$. Both are formalized cleanly (`IsAdmissibleControlPair`, `IsConstrainedControlPair`), with endpoint behavior handled seamlessly in $[0, T]$ equivalences (`UnconstrainedControl.lean`, `ConstrainedControl.lean`).
4. **Notation reuse for $m$ and $\mathcal{L}_{\mathrm{log}}$ boundary symmetry** (`numerical_simpler.tex` line 3, `sec_constrained.tex` lines 71–72): Section 5 explicitly notes that $m$ changes meaning from number of state constraints to physical spatial dimension (`d` in Lean); in Section 4.2, Eq. (16) (`sec_constrained.tex`), the four boundary terms sum $\beta_a(\mathbf{x}_0 - \mathbf{x}(0)) + \beta_a(\mathbf{x}(0) - \mathbf{x}_0)$ (and at $T$), whose nonzero minimum $4 \varepsilon \beta_a(\mathbf{0})$ (rather than $0$) is characterized in `sympLogPenaltyLoss_bd_eq_min_iff`.
5. **Pairwise indexing convention & closed vs open balls** (`numerical_simpler.tex` line 41, `numerical_multidrones.tex` lines 19 & 47, `numerical_3d.tex` line 38): 1-based indexing $k = i + (j - 1)(j - 2)/2$ ($1 \le i < j \le M$) corresponds to 0-based `dronePairEquiv` $i + j(j - 1)/2$ ($0 \le i < j < M$). Safe-zone radii $C_{d,\mathrm{safe}} > C_d$ upgrade open-ball non-overlap into closed-ball separation (`disjoint_closedBall_of_*` in `ObstacleClearance.lean`). In Section 5.1 (`numerical_simpler.tex` line 55), Table 2 omits obstacle violation when reporting linear-initialization minimal constraint `-1.00`, which matches the exact inter-drone clearance `-1` (`test1_affineInterp_cost_and_collision`) for $C_d = 1/2$ (`C_o` not printed numerically in prose, shown as rounded-rectangle size in the Section 5.1 initial-position figure).

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2201_05475
lake exe axioms --module Papers.arxiv_2201_05475
```
