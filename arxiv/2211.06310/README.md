# Reference Governor Design in the Presence of Uncertain Polynomial Constraints

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory and longitudinal aircraft control example from
Rick Schieni, Chengwei Zhao, Michael Malisoff, and Laurent Burlion, *"Reference Governor Design in
the Presence of Uncertain Polynomial Constraints"* (`arXiv:2211.06310v2`).

## Formalization Notes

The notes below record four minor typographical discrepancies identified in the compiled LaTeX
source `Main.tex` (`arXiv:2211.06310v2`) during formalization,
together with the amended formulations used in the Lean 4 modules and compiling counterexamples.

### 1. Kronecker Power Dimension $n_x^p$ vs. $p n_x$ (Section 2.1, Eqs. (2) and (4))

- **Compiled source (`Main.tex:128, 150`)**: Eq. (2) writes $x^{p\otimes} \in \mathbb{R}^{p n_x}$,
  and Eq. (4) writes $M_c(n_x, p) \in \mathbb{R}^{\sigma(n_x, p) \times p n_x}$ and
  $M_e(n_x, p) \in \mathbb{R}^{p n_x \times \sigma(n_x, p)}$.
- **Note**: Because $x^{p\otimes} = \bigotimes_{i=1}^p x$ is the $p$-fold Kronecker product
  of $x \in \mathbb{R}^{n_x}$, its ambient dimension is $n_x^p$ rather than $p n_x$ (for example,
  when $n_x = 2$ and $p = 3$, $n_x^p = 8 \ne 6 = p n_x$).
- **Formalization & Counterexample**: In [`KroneckerMonomial.lean`](Papers/arxiv_2211_06310/KroneckerMonomial.lean),
  `kronPowVec` and `kronPowMat` are indexed by `Fin p → ι` of cardinality $n_x^p$, and
  `card_kronPowIdx_two_three` (`2 ^ 3 ≠ 3 * 2`) and `card_kronPowIdx_three_two` (`3 ^ 2 ≠ 2 * 3`)
  verify the discrepancy.

### 2. Augmented State Dimension in Constraint Coefficients (Section 2.2, Eq. (8))

- **Compiled source (`Main.tex:181`)**: For the polynomial constraints
  $f_i(x_v, \theta) = d_{i,0}\theta + \sum_{j=1}^p (c_{i,j} x_v^j + d_{i,j}\theta x_v^j) \le h_i$,
  the text states that the row matrices $c_{i,j}$ and $d_{i,j}$ lie in
  $\mathbb{R}^{1 \times \sigma(n_x, j)}$ and $\mathbb{R}^{1 \times n_\theta \sigma(n_x, j)}$,
  respectively.
- **Note**: Because $x_v = [x^\top, v^\top]^\top \in \mathbb{R}^{n_x + n_v}$, its reduced
  degree-$j$ monomial vector $x_v^j$ has dimension $\sigma(n_x + n_v, j)$ rather than
  $\sigma(n_x, j)$ whenever $n_v > 0$.
- **Formalization & Counterexample**: In [`UncertainConstraints.lean`](Papers/arxiv_2211_06310/UncertainConstraints.lean)
  (`UncertainPolyConstraint (n_x + n_v) n_θ n_c p`), the monomial coefficients are indexed by
  `Sym (Fin (n_x + n_v)) (j.1 + 1)` of cardinality $\sigma(n_x + n_v, j + 1)$, and
  `erratum_eq8_sigma_dim_counterexample` in [`AircraftExample.lean`](Papers/arxiv_2211_06310/AircraftExample.lean)
  verifies $\sigma(2 + 1, 1) = 3 \ne 2 = \sigma(2, 1)$ for the Section 4 dimensions
  $(n_x, n_v) = (2, 1)$.

### 3. State-Reference Dimension Notation $n_x + n_v$ vs. $n_x + n_p$ (Section 3.2, Eq. (22))

- **Compiled source (`Main.tex:317`)**: Following Eq. (22) (the definition of $O_{\infty,X}$), the
  text states:
  *"where $x_v(k)$ is the first $n_x + n_p$ components of (19) at time instant $k$ corresponding to
  the initial state $x_v(0)$."*
- **Note**: The vector $x_v = [x^\top, v^\top]^\top$ has dimension $n_x + n_v$ (the symbol
  $n_p$ is undefined in the paper and is a typographical slip for $n_v$).
- **Formalization & Counterexample**: In [`MOASAndGovernor.lean`](Papers/arxiv_2211_06310/MOASAndGovernor.lean)
  (`nonlinearMOASHorizon`, `nonlinearMOAS`), $x_v(k)$ has dimension $n_x + n_v$, and
  `erratum_eq21_dim_counterexample` in [`AircraftExample.lean`](Papers/arxiv_2211_06310/AircraftExample.lean) verifies
  $n_x + n_v = 3 \ne 5 = n_x + p$ for the Section 4 parameters $(n_x, n_v, p) = (2, 1, 3)$.

### 4. Time-Shift Argument $t - \sigma$ in the Algebraic Lift Estimator (Section 4, Eq. (30))

- **Compiled source (`Main.tex:415`)**: Eq. (30) (the receding-horizon algebraic lift estimator)
  prints $\sigma$ in place of $t - \sigma$ in the kernel over $[t - T, t]$:
  $$-\frac{d_1}{J}\hat{L}(t) = \frac{5!}{2T^5}\int_{t-T}^t \left\{[(T - \sigma)^2 - 4\sigma(T - \sigma) + \sigma^2]\alpha(\sigma) - \frac{d_2}{2J}\sigma^2(T - \sigma)^2 u(\sigma)\right\} d\sigma.$$
- **Note**: With $\sigma$ instead of $t - \sigma$, the kernel is not translation-invariant
  in $t$ and fails to annihilate constant signals $\alpha(\sigma) \equiv c$ when $t \ne T$: for
  $\alpha(\sigma) \equiv 1$, $u(\sigma) \equiv 0$, $t = 2$, and $T = 1$ (so $\ddot{\alpha} \equiv 0$
  and $F_y \equiv 0$), the unshifted integral evaluates to $6$ and Eq. (30) yields $360 \ne 0$.
  Replacing $\sigma$ by $t - \sigma$ (matching the receding-horizon convolution form
  $\int_{t-T}^t \{[T^2 - 6T(t - \sigma) + 6(t - \sigma)^2]\alpha(\sigma) - \frac{d_2}{2J}[T - (t - \sigma)]^2(t - \sigma)^2 u(\sigma)\}\,d\sigma$)
  recovers constant aerodynamic terms exactly via double integration by parts.
- **Formalization & Counterexample**: In [`AircraftExample.lean`](Papers/arxiv_2211_06310/AircraftExample.lean),
  `erratum_eq29_unshifted_kernel_counterexample` proves that `unshiftedLiftEstimator` evaluates to
  $360 \ne 0$ for $\alpha \equiv 1$, $u \equiv 0$, $t = 2$, $T = 1$, while
  `repairedLiftEstimator_eq_of_const_lift` proves exact recovery for all $t \in \mathbb{R}$ and
  $T > 0$.

## Source & Attribution

- **Title**: *Reference Governor Design in the Presence of Uncertain Polynomial Constraints*
- **Author(s)**: Rick Schieni, Chengwei Zhao, Michael Malisoff, Laurent Burlion
- **Copyright**: Copyright © 2022 Rick Schieni, Chengwei Zhao, Michael Malisoff, Laurent Burlion (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.06310 (`arXiv:2211.06310v2`); arXiv eess.SY (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, algebraic identities, invariance and inner-approximation theorems, reference
governor feasibility and exponential convergence results, and the analytical derivations of the
Section 4 aircraft example from `Main.tex` (`arXiv:2211.06310v2`)
are formalized and proved in Lean 4 **under standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`).

- **Mathematical scope**: Covers Sections 2.1–2.2, 3.1–3.3, and 4 of `arXiv:2211.06310v2`,
  including four minor typographical corrections documented with compiling counterexamples in
  `## Formalization Notes`.
- **Numerical simulation figures & solver iteration counts**: Section 4 also displays four
  closed-loop time-series simulation plots (`Figures/Constrained_Outputs.pdf`,
  `Figures/Uncertain_Polynomial_Constraint.pdf`, `Figures/Con_Out_Par_Dist.pdf`,
  `Figures/Unc_Par_Dist.pdf`) and reports empirical polyhedral LP-reduction counts
  (`t* = 75, 42, 47, 50` iterations and `105, 2062, 81, 14067` non-redundant inequalities) from
  numerical simulations; those empirical simulation outputs are outside the mathematical theorem
  statements formalized here.

## Module Structure

- [`Papers/arxiv_2211_06310.lean`](Papers/arxiv_2211_06310/): Umbrella module importing all five
  paper modules under `namespace Papers.arxiv_2211_06310`.
- [`KroneckerMonomial.lean`](Papers/arxiv_2211_06310/KroneckerMonomial.lean): Kronecker vector products (`kronVec`),
  redundant Kronecker powers (`kronPowVec`), reduced monomial vectors (`monomialVec`) indexed by
  `Sym ι p`, dimension formula $\sigma(n, p) = \binom{n + p - 1}{p}$, compression/expansion
  matrices ($M_c, M_e$), braiding matrices ($\Gamma$), and Schur stability of induced symmetric
  matrix powers (`IsSchurStable.symPowerMat`) (Section 2.1, Eqs. (1)–(6)).
- [`LiftedDynamics.lean`](Papers/arxiv_2211_06310/LiftedDynamics.lean): Discrete-time plant and geometrically decaying
  virtual reference trajectories (`plantTraj`, `virtualRef`, `augVec`), inductive monomial
  propagation matrices (`phiCoeff`), lifted state $X_v = [x_v, x_v^2, \dots, x_v^p]^\top$
  (`extState`, `extState_linearStep`), Schur stability of $\Phi$ (`isSchurStable_extStateMat`),
  and nonzero constant reference equilibrium shift $\bar{x} = (I - A)^{-1} B r$
  (`shiftedPlantTraj_eq_plantTraj`) (Sections 2.2 and 3.1, Eqs. (7), (10)–(21)).
- [`UncertainConstraints.lean`](Papers/arxiv_2211_06310/UncertainConstraints.lean): Uncertain polynomial constraints
  $f_i(x_v, \theta) \le h_i$ (`UncertainPolyConstraint`), affine-in-$\theta$ and linear-in-$X_v$
  lifting $D_0 \theta + C_0 X_v + C_1(\theta \otimes X_v) \le H$ (`polyEval_eq_affine_theta`),
  hyperrectangle parameter box $[\theta_{\min}, \theta_{\max}]$ (`paramBox`, `boxVertex`,
  `range_boxVertex_eq_extremePoints`), and exact equivalence with $2^{n_\theta} n_c$
  parameter-free vertex linear inequalities
  (`forall_mem_paramBox_polyEval_le_iff_vertexConstraint`) (Sections 2.2 and 3.2,
  Eqs. (8)–(9), (23)–(24)).
- [`MOASAndGovernor.lean`](Papers/arxiv_2211_06310/MOASAndGovernor.lean): Exact nonlinear uncertain maximal output
  admissible set (`nonlinearMOAS`), finite determination (`IsFinitelyDeterminedMOAS`), two-step
  disturbance-bounded surrogate MOAS (`surrogateMOAS`), compactness, convexity, and finite
  determination (`surrogateMOAS_isCompact_convex_finitelyDetermined`), inner-approximation
  inclusion (`innerApprox_subset_nonlinearMOAS`), online reference governor update
  (`optimalLambda`, `governorClosedLoop`), recursive feasibility
  (`governor_closedLoop_admissible`, `governor_closedLoop_polyEval_le`), and exponential
  reference convergence $v(k) \to 0$ (`tendsto_governor_closedLoop_ref_zero`) (Sections 3.2 and
  3.3, Eqs. (22), (25)–(28)).
- [`AircraftExample.lean`](Papers/arxiv_2211_06310/AircraftExample.lean): Longitudinal aircraft model, dynamic inversion
  control law (`dynamicInversionControl`, `aircraftClosedLoop_accel_cancellation`), repaired
  algebraic integral lift estimator (`repairedLiftEstimator_eq_of_const_lift`), zero-order-hold
  matrix exponential identity (`aircraftF_mul_integral_exp`), quadratic Lyapunov Schur stability
  proof (`aircraftA_isSchurStable`), uncertain polynomial constraint instantiation over the
  $\pm 20\%$ parameter box (`aircraft_vertexConstraint_equivalence`), interior feasibility
  witness (`aircraft_zero_mem_paramBox_feasible`), and counterexamples for the four compiled
  source discrepancies (Section 4, Eqs. (29)–(33)).
- [`PaperLib/Optimization/Control/RobustOutputSet.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/Control/RobustOutputSet.lean):
  Supporting control-theoretic library module providing Schur stability closure for block
  upper-triangular, block-diagonal, and Kronecker-product matrices, steady-state equilibria
  $(I - A)^{-1} B r$, and Gilbert–Tan / Gilbert–Kolmanovsky finite determination of linear
  maximal output admissible sets.
