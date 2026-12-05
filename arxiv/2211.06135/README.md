# Optimal Demand Shut-offs of AC Microgrid using AO-SBQP Method

Lean 4 (`v4.36.0`) formalization of the steady-state alternating-current (AC) microgrid
optimal demand shut-off problem and the Alternating Optimization Sequential Boolean Quadratic
Programming (AO-SBQP) algorithm from Xu Du, Shijie Zhu, Yifei Wang, Boyu Han, and Xiaohe He
(`arXiv:2211.06135`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Xu Du,
Shijie Zhu, Yifei Wang, Boyu Han, and Xiaohe He, *Optimal Demand Shut-offs of AC Microgrid using
AO-SBQP Method* (`arXiv:2211.06135`, compiled LaTeX source
`ifacconf.tex`). Every item below targets the compiled source
text prior to `\end{document}`, includes a machine-checked Lean 4 counterexample on genuine
carriers satisfying all standing assumptions of the paper, and documents the repaired Lean 4
statement proved in this formalization.

---

### 1. Sign of Linearized Physical Constraints in the Approximate BQP Subproblem

- **Source location**: Section 4.1, Eqs. (7) and (7b), referring to the physical constraint vector
  $C(x, u, y) \le 0$ defined in Section 3, Eqs. (3b) and (4).
- **Note**: In Section 3, the physical equality and box constraints are written in
  nonpositive form $C(x, u, y) \le 0$, where $C$ includes the state-bound rows
  $\underline{x} - x \le 0$ and $x - \overline{x} \le 0$. In Section 4.1, the linearized
  inequality in the BQP subproblem is written as
  $$b + A (y - \tilde{y}) \ge 0 \qquad \text{with } A = \nabla_y C(\tilde{x}, \tilde{u}, \tilde{y}),\;\; b = C(\tilde{x}, \tilde{u}, \tilde{y}).$$
  Because the box-constraint rows of $C$ do not depend on $y$, the corresponding rows of
  $\nabla_y C$ vanish, so $b + A(y - \tilde{y}) \ge 0$ forces both $\underline{x} - \tilde{x} \ge 0$
  and $\tilde{x} - \overline{x} \ge 0$, which is impossible whenever any bus has strictly separated
  voltage bounds $\underline{v}_{k_0} < \overline{v}_{k_0}$.
- **Lean counterexample**:
  - General theorem [`not_isBQPFeasible_pos_jac_of_lt_bounds`](Papers/arxiv_2211_06135/MicrogridLagrangian.lean): proves
    `¬ IsBQPFeasible (mg.physConstraintJacY yTilde) (mg.physConstraintVec x u yTilde) yTilde y`
    for every `y` whenever `∃ k₀, mg.xLo.volt k₀ < mg.xHi.volt k₀`.
  - Concrete intended-domain witness [`not_isBQPFeasible_pos_jac_ieee5BusOperating`](Papers/arxiv_2211_06135/NumericalCase.lean):
    instantiates the infeasibility on the feasible 5-bus AC microgrid operating point
    `(ieee5BusOperatingState, ieee5BusOperatingInput, ieee5BusOperatingSwitch)`.
- **Formalized statement**: Negating both the Jacobian and right-hand side,
  $$A = -\nabla_y C(\tilde{x}, \tilde{u}, \tilde{y}), \qquad b = -C(\tilde{x}, \tilde{u}, \tilde{y}),$$
  yields the first-order Taylor inner approximation $-C(\tilde{x}, \tilde{u}, \tilde{y}) -
  \nabla_y C(\tilde{x}, \tilde{u}, \tilde{y})(y - \tilde{y}) \ge 0$ of $C(x, u, y) \le 0$ and
  guarantees feasibility at $y = \tilde{y}$ whenever $C(\tilde{x}, \tilde{u}, \tilde{y}) \le 0$
  and $\tilde{y} \in [0, 1]^{\mathcal{D}}$
  ([`isBQPFeasible_neg_jac_of_physConstraintVec_nonpos`](Papers/arxiv_2211_06135/MicrogridLagrangian.lean)).

---

### 2. Active Box-Constraint Right-Hand Sides in the Step-Variable KKT System

- **Source location**: Section 4.2, Eq. (9) and the subsequent block KKT system.
- **Note**: Rewriting the subproblem constraints $y \ge 0$ and $\mathbf{1} - y \ge 0$ in
  the primal step variable $\Delta y = y - \tilde{y}$ gives $\tilde{y} + \Delta y \ge 0$ and
  $(1 - \tilde{y}) - \Delta y \ge 0$. In the block KKT linear system (lines 504–522), the rows
  corresponding to active lower and upper box constraints $y_{\mathrm{act}} = 0$ and
  $(\mathbf{1} - y)_{\mathrm{act}} = 0$ are written with right-hand sides $0$ and $0$ (which
  corresponds to $\Delta y_{\mathrm{act}} = 0$ rather than $y_{\mathrm{act}} = 0$ and
  $(\mathbf{1} - y)_{\mathrm{act}} = 0$). Whenever a box constraint is active at $y$ while
  $\tilde{y}$ lies in the interior $(0, 1)^{\mathcal{D}}$, the active step coordinates are
  nonzero.
- **Lean counterexample**: [`exists_bqpKKT_nonzero_active_box_rhs_fin2`](Papers/arxiv_2211_06135/NumericalCase.lean)
  constructs a 2-variable BQP with $Q = -I_2$, $g = (-1, 1)^\top$, $\tilde{y} = (1/4, 3/4)^\top$,
  $\rho = 1$, and $A = 0, b = 0$, where $y^* = (0, 1)^\top$ is the unique global maximizer and
  satisfies `IsBQPKKT` with lower bound active at index `0` ($y^*_0 = 0$) and upper bound active
  at index `1` ($1 - y^*_1 = 0$), yet $(y^* - \tilde{y})_0 = -1/4 \neq 0$ and
  $-(y^* - \tilde{y})_1 = -1/4 \neq 0$.
- **Formalized statement**: [`active_lower_step_eq_neg`](Papers/arxiv_2211_06135/BQPConvergence.lean) and
  [`active_upper_step_eq_neg_one_sub`](Papers/arxiv_2211_06135/BQPConvergence.lean) prove the exact step equations
  $\Delta y_k = -\tilde{y}_k$ (when $y_k = 0$) and $-\Delta y_k = -(1 - \tilde{y}_k)$ (when
  $1 - y_k = 0$). Because the stationarity row is unaffected, the primal step formula
  $\Delta y^*(\rho) = -Q^{-1}(g - \rho\nabla\phi(\tilde{y}) + A^\top\lambda + \mu - \gamma)$
  (line 525) holds verbatim ([`bqpKKT_step_eq_neg_inv_mulVec`](Papers/arxiv_2211_06135/BQPConvergence.lean)).

---

### 3. Active-Set LICQ vs. Full Row Rank of the Affine Constraint Matrix $A$

- **Source location**: Section 4.2, Assumption 1.
- **Note**: Assumption 1 states that the affine constraint Jacobian $A$ has full row rank
  at $y^*$ and concludes that the gradients of all active inequality and equality constraints are
  linearly independent. Even when $A$ has full row rank, an active affine constraint can be
  linearly dependent on active unit-box constraints $y_k = 0$ or $1 - y_k = 0$ (which are
  ubiquitous at binary points $y^* \in \{0, 1\}^{\mathcal{D}}$).
- **Lean counterexample**: [`exists_fullRowRank_not_hasBQPLICQ_fin2`](Papers/arxiv_2211_06135/NumericalCase.lean) exhibits
  $A = [1,\; 0] \in \mathbb{R}^{1 \times 2}$ (which has full row rank 1,
  `∀ μ, Aᵀ *ᵥ μ = 0 → μ = 0`), $b = [-1]$, $\tilde{y} = (0, 0)^\top$, and the feasible binary
  point $y^* = (1, 0)^\top$, where both the affine constraint $b + A(y^* - \tilde{y}) = 0$ and
  the upper box constraint $1 - y^*_0 = 0$ are active with opposite gradients $(1, 0)^\top$ and
  $(-1, 0)^\top$, violating active-set LICQ (`¬ HasBQPLICQ A b yTilde yStar`).
- **Formalized statement**: [`HasBQPLICQ`](Papers/arxiv_2211_06135/BQPConvergence.lean) directly requires trivial kernel
  of the combined active affine and box constraint gradients, which is both necessary and
  sufficient for uniqueness of the KKT multipliers $(\lambda, \mu, \gamma)$
  ([`unique_bqpKKT_multipliers_of_hasBQPLICQ`](Papers/arxiv_2211_06135/BQPConvergence.lean)).

---

### 4. Line-Search Step Ratio vs. Penalty-Threshold Local Binary Convergence

- **Source location**: Section 4.2, Theorem 1 and its proof (Eq. (10)).
- **Note**: In the proof of Theorem 1, the step size
  $$\alpha = -\frac{\tilde{y}^\top \nabla\phi(\tilde{y})}{\Delta y^*(\rho)^\top \nabla\phi(\tilde{y})}$$
  is chosen so that $(\tilde{y} + \alpha \Delta y^*(\rho))^\top \nabla\phi(\tilde{y}) = 0$.
  Because $\phi(y) = y^\top(\mathbf{1} - y)$ is strictly concave and quadratic rather than linear
  in $y$, annihilating the linear inner product $y^\top \nabla\phi(\tilde{y})$ does not drive
  $\phi(y)$ to zero (indeed $\nabla\phi(\tilde{y}) = \mathbf{1} - 2\tilde{y}$ vanishes identically
  at the midpoint $\tilde{y} = \frac{1}{2}\mathbf{1}$, where $\phi(\tilde{y}) = |\mathcal{D}|/4$
  attains its global maximum), and can strictly increase $\phi(y)$.
- **Lean counterexample**: [`exists_line_search_ratio_worsens_penalty_fin2`](Papers/arxiv_2211_06135/NumericalCase.lean)
  evaluates the formula at $\tilde{y} = (1/4, 3/4)^\top$ and $y^* = (1, 0)^\top$: the ratio
  gives $\alpha = 1/3$ and $y_{\mathrm{ls}} = \tilde{y} + \alpha(y^* - \tilde{y}) = (1/2, 1/2)^\top$,
  satisfying $y_{\mathrm{ls}}^\top \nabla\phi(\tilde{y}) = 0$ while strictly increasing the
  complementarity penalty from $\phi(\tilde{y}) = 3/8$ to $\phi(y_{\mathrm{ls}}) = 1/2$.
- **Formalized statement**: Under negative semidefiniteness of $Q$ (`(-Q).PosSemidef`) and
  initialization in the open $\ell_\infty$-basin $\|\tilde{y} - y^*\|_\infty \le \delta < \frac{1}{2}$
  of a feasible binary vector $y^*$, the basin separation bound
  $(1 - 2\delta)\|y - y^*\|_1 \le \nabla\phi(\tilde{y})^\top (y - y^*)$
  ([`complPenaltyGrad_dotProduct_sub_ge`](Papers/arxiv_2211_06135/BQPConvergence.lean)) implies that whenever $\rho$
  exceeds the local gradient threshold $|g_k + (Q(y^* - \tilde{y}))_k| < \rho(1 - 2\delta)$ for
  all $k$, $y^*$ is the unique global maximizer of the BQP subproblem in a single step
  ($\alpha = 1$) with $\phi(y^*) = 0$
  ([`eq_binary_of_isBQPSubproblemOpt_large_penalty`](Papers/arxiv_2211_06135/BQPConvergence.lean)), and the geometric
  penalty schedule $\rho_n = \beta^n \rho_0$ ($\beta > 1$) converges to $y^*$ in finitely many
  steps ([`finite_step_convergence_bqp_penalty_schedule`](Papers/arxiv_2211_06135/BQPConvergence.lean); see also
  [`exists_bqp_local_convergence_witness_fin2`](Papers/arxiv_2211_06135/NumericalCase.lean) and
  [`eq_binary_of_isRelaxedIIOpt_large_penalty`](Papers/arxiv_2211_06135/RelaxedAO2.lean)).

---

### 5. Merit Function Ascent Direction and Fixed-Frame Objective

- **Source location**: Section 4.2, Eq. (8) and surrounding prose.
- **Note**: Section 4.2 defines the outer-loop merit function
  $\psi(y) = \frac{1}{2} y^\top Q y + g^\top y - \rho \phi(y)$ (Eq. (8)) and states that
  $\psi(y)$ is "non-increasing" toward Eq. (7) due to the "local convexity" of $\upsilon(y)$ and
  the gradient identity $\nabla\psi(y^k)^\top \Delta y = \nabla\upsilon(y^k)^\top \Delta y$.
  Because both Eq. (7) and Eq. (8) are **maximization** problems with $Q$ negative semidefinite
  (local concavity rather than convexity), the merit function is **non-decreasing** (ascent)
  rather than non-increasing. Moreover, the gradient identity at $y^k$ holds for the fixed-frame
  quadratic model $\upsilon(y) = \frac{1}{2} y^\top Q y + (g - \rho\nabla\phi(y^k))^\top y$
  (Eq. (6), `bqpFixedFrameObj`) rather than the shifted-argument objective $\upsilon(y - \tilde{y})$
  in Eq. (7a) (`bqpSubproblemObj`).
- **Formalized statement**: [`fderiv_bqpMerit_eq_fderiv_bqpFixedFrameObj_at_self`](Papers/arxiv_2211_06135/BQPConvergence.lean)
  establishes exact Fréchet-derivative agreement between `bqpMerit Q g ρ` and
  `bqpFixedFrameObj Q g yk ρ` at `yk` for symmetric `Q`.
  [`bqpMerit_le_of_isBQPFixedFrameOpt`](Papers/arxiv_2211_06135/BQPConvergence.lean) and
  [`bqpMerit_mono_of_isBQPFixedFrameOpt`](Papers/arxiv_2211_06135/BQPConvergence.lean) prove the quantitative maximization
  ascent inequality $\psi(y^k) + \rho \|y^{\mathrm{next}} - y^k\|_2^2 \le \psi(y^{\mathrm{next}})$
  and monotonicity $\psi(y^k) \le \psi(y^{\mathrm{next}})$ (for $0 \le \rho$) when
  $y^{\mathrm{next}}$ maximizes `bqpFixedFrameObj Q g yk ρ` (`IsBQPFixedFrameOpt`).

## Source & Attribution

- **Title**: *Optimal Demand Shut-offs of AC Microgrid using AO-SBQP Method*
- **Author(s)**: Xu Du, Shijie Zhu, Yifei Wang, Boyu Han, Xiaohe He
- **Copyright**: Copyright © 2022 Xu Du, Shijie Zhu, Yifei Wang, Boyu Han, Xiaohe He (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.06135 (`arXiv:2211.06135`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Lean Code License**: Apache-2.0
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Summary

This development formalizes the mathematical models, reformulations, optimality conditions,
convergence theorems, algorithmic relaxations, and concrete network benchmarks of
`arXiv:2211.06135` (`ifacconf.tex`) under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms:

- **AC Power Grid & Power-Flow Physics (Section 2)**: Sparse complex Laplacian admittance matrix
  $G + \mathfrak{i}B$, bus voltage-angle state space, slack-bus angle gauge invariance, line and
  nodal active/reactive power flows $\Pi_{k,l}(x)$ and $P_k(x)$, complex phasor power-injection
  identities, network ohmic active and reactive loss nonnegativity, and the modified IEEE 5-bus
  network topology.
- **MBNLP & MPCC Formulations (Section 3)**: Steady-state AC microgrid demand shut-off mixed
  Boolean nonlinear program (MBNLP), limited-supply blackout theorem ($y \neq \mathbf{1}$),
  $(8|\mathcal{N}| + 4|\mathcal{G}|)$-dimensional physical constraint vector $C(x, u, y)$,
  unit-interval linear complementarity $0 \le y_k \perp (1 - y_k) \ge 0$, and exact feasible-set
  and global-optimizer equivalence between MBNLP and MPCC.
- **Lagrangian, Approximate BQP & Local Binary Convergence (Sections 4.1–4.2)**: Exact analytical
  $y$-derivatives $g = \nabla_y E$, $A = \nabla_y C$, and $Q = \nabla_y^2 \mathcal{L}_0$, exact
  second-order Taylor expansion of $\mathcal{L}_0$ in $y$, bilinear complementarity penalty
  $\phi(y) = y^\top(\mathbf{1} - y)$ and $\ell_1$/$\ell_2^2$ binary-rounding bounds, approximate
  BQP subproblem existence and strict-concavity uniqueness, diagonal shift regularization
  ($Q \leftarrow Q - \rho I$), KKT optimality system, active-set LICQ and multiplier uniqueness,
  outer merit function $\psi(y)$ directional-gradient agreement and quantitative ascent, and
  penalty-threshold one-step / finite-step geometric schedule convergence to binary solutions.
- **AO-SBQP Algorithm & Aggregate Power-Balance Relaxations (Section 4.3 & Section 5.2)**:
  Continuous optimal power flow subproblem (AO1) compactness and existence, sequential BQP
  damped line search and finite-step inner termination (AO2), outer AO-SBQP iterate feasibility
  and objective monotonicity, aggregate active/reactive power-balance relaxation, and the
  `Relaxed AO2`, `Mixed AO2`, `Relaxed I`, and `Relaxed II` variations (including exact one-step
  local binary convergence for `Mixed AO2` and `Relaxed II`).
- **Concrete Intended-Domain Witnesses, Counterexamples & IEEE 30-Bus Case Study (Section 5)**:
  Exact nonlinear AC power-flow operating point on the modified IEEE 5-bus microgrid, explicit
  finite-dimensional counterexamples documenting four statement discrepancies in Sections 4.1–4.2
  (see `## Formalization Notes`), and the modified IEEE 30-bus problem dimensions (`60` states,
  `12` inputs, `30` switches, `264` physical constraints, `30 < 264` overdetermined BQP system),
  Table 3 generator dispatch totals (`1.609` p.u. active, `0.778` p.u. reactive), and Table 1
  binary-rounding guarantees.

*Scope boundary*: Empirical CasADi/IPOPT solver runs, wall-clock execution times (Table 1), and
trajectory plots (Figures 2–3) are computational experiments outside the scope of deductive
formal proof.

## Section-to-Module Map

| Paper Section | Lean Module | Key Contents |
|:--- |:--- |:--- |
| Umbrella export | [`Papers/arxiv-2211.06135.lean`](Papers/arxiv_2211_06135/) | Re-exports all nine submodules |
| Sections 1–2 | [`PowerGrid.lean`](Papers/arxiv_2211_06135/PowerGrid.lean) | Subvector/submatrix restrictions, `ACPowerNetwork`, admittance Laplacian, `ACBusState`, slack gauge |
| Section 2 | [`PowerFlow.lean`](Papers/arxiv_2211_06135/PowerFlow.lean) | `linePowerFlow`, `nodalPowerFlow`, phasor identity, ohmic loss nonnegativity, `ieee5BusNetwork` |
| Sections 3, 4.1–4.2 | [`ApproximateBQP.lean`](Papers/arxiv_2211_06135/ApproximateBQP.lean) | `IsUnitComplementarity`, `complPenalty`, `roundToBinary`, `bqpSubproblemObj`, `IsBQPFeasible`, `Q - ρ I` |
| Section 4.2 | [`BQPConvergence.lean`](Papers/arxiv_2211_06135/BQPConvergence.lean) | `bqpLagrangian`, `IsBQPKKT`, `HasBQPLICQ`, `bqpMerit`, local basin & finite-step binary convergence |
| Sections 2–3 | [`MicrogridModel.lean`](Papers/arxiv_2211_06135/MicrogridModel.lean) | `GenInput`, `ACMicrogrid`, `netPowerSupply`, MBNLP, `PhysConstraintIdx`, MPCC equivalence |
| Section 4.1 | [`MicrogridLagrangian.lean`](Papers/arxiv_2211_06135/MicrogridLagrangian.lean) | `microgridLagrangian`, `mpccObjGradY`, `physConstraintJacY`, `microgridHessianY`, Taylor exactness |
| Section 4.3 | [`AOSBQP.lean`](Papers/arxiv_2211_06135/AOSBQP.lean) | `IsAO1Feasible`, `IsAO1Opt`, `ao2LineSearchStep`, `ao2_inner_finite_termination`, `AOSBQPIterate` |
| Sections 4.3, 5.2 | [`RelaxedAO2.lean`](Papers/arxiv_2211_06135/RelaxedAO2.lean) | `IsRelaxedPowerBalance`, `IsRelaxedAO2Opt`, `IsMixedAO2Opt`, `IsRelaxedIOpt`, `IsRelaxedIIOpt` |
| Sections 4.1–4.2, 5 | [`NumericalCase.lean`](Papers/arxiv_2211_06135/NumericalCase.lean) | `ieee5BusMicrogrid` witness, Section 4.1–4.2 counterexamples, `ieee30GenBuses`, Tables 1–3 |

## Building & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2211_06135'
lake exe axioms --module 'Papers.arxiv_2211_06135'
```
