# Feedback Design for Devising Optimal Epidemic Control Policies (`arXiv:2211.11258`)

Lean 4 formalization of Muhammad Umar B. Niazi, Philip E. Paré, and Karl H. Johansson,
*Feedback Design for Devising Optimal Epidemic Control Policies*, `arXiv:2211.11258`.

## Formalization Notes

The notes below record five minor typographical and domain-quantifier discrepancies identified in the compiled LaTeX source `arXiv_-_01Apr23.tex` of Muhammad Umar B. Niazi, Philip E. Paré, and Karl H. Johansson, *Feedback Design for Devising Optimal Epidemic Control Policies* (`arXiv:2211.11258`), together with the corresponding Lean 4 formalizations and counterexamples.

### 1. Matrix Symbol $\hat{G}$ in the $(2, 1)$ Block of LMI `(9a)`

- **Source location**: `arXiv_-_01Apr23.tex`, Section 5, Equation `(9a)` (, lines 398–401).
- **Note**: The $(1, 2)$ block of the linear matrix inequality is written $(P - R\hat{C})\hat{G} \in \mathbb{R}^{n_x \times n_f}$ using the estimated input matrix $\hat{G} = G(\hat{\theta})$, whereas the $(2, 1)$ block is printed as $G^\top (P - R\hat{C})^\top$ using the unhatted $G$ instead of $\hat{G}^\top (P - R\hat{C})^\top$. When $\hat{G}$ and $G$ differ (or have different column counts), the matrix fails to be symmetric (or well-typed).
- **Formalization resolution**: `Papers.arxiv_2211_11258.lmi1Mat` in [`Observer.lean`](Papers/arxiv_2211_11258/Observer.lean) defines the $(2, 1)$ block as `((P - R * Chat) * Ghat)ᵀ`, restoring symmetry (`isSymm_lmi1Mat`) as required for a negative-definite matrix inequality.

### 2. Global vs. Local-Domain Lipschitz Hypothesis in Theorem 1

- **Source location**: `arXiv_-_01Apr23.tex`, Section 2 Equation `(2)` (, lines 183–186) and Section 5 Theorem 1 (, lines 419–425).
- **Note**: Equation `(2)` states $\|f(Hx, u) - f(H\hat{x}, u)\| \le \ell \|Hx - H\hat{x}\|$ only for $x, \hat{x} \in \mathcal{X}$. However, in the error dynamics proof (, line 440), Theorem 1 applies `(2)` to $\tilde{f}(t) = f(Hx(t), \bar{u}(t)) - f(q(t), \bar{u}(t))$, where $q(t) = H\hat{x}(t) + K(\bar{y}(t) - \hat{C}\hat{x}(t))$ depends on the arbitrary observer state $z(t)$, measurement noise $v(t)$, and gain $K$, and need not lie in $H\mathcal{X}$ even when $x(t) \in \mathcal{X}$. For general nonlinearities (such as bilinear terms $z_0 z_1$ outside a bounded box), a Lipschitz bound restricted to $H\mathcal{X}$ does not control $\|f(Hx, \bar{u}) - f(q, \bar{u})\|$ when $q \notin H\mathcal{X}$.
- **Formalization resolution**: [`Observer.lean`](Papers/arxiv_2211_11258/Observer.lean) proves Theorem 1 under `Papers.arxiv_2211_11258.IsGlobalFirstArgLipschitz f U_dom ℓ` (`observer_iss_error_bound`) and also provides the local-domain variant `observer_iss_error_bound_of_isOutputLipschitzOn` under `IsOutputLipschitzOn H f X_dom U_dom ℓ` when $x(t) \in X_{\mathrm{dom}}$ and $q(t) \in H(X_{\mathrm{dom}})$ along the trajectory.

### 3. Time Argument $t_1 - t_0$ vs. $t_1$ in the Class-$\mathcal{KL}$ Bound `(10)`

- **Source location**: `arXiv_-_01Apr23.tex`, Section 5, Theorem 1 (, lines 422–424).
- **Note**: Equation `(10)` writes the transient decay term as $\beta(\|x(t_0) - \hat{x}(t_0)\|, t_1)$ with $t_1$ instead of the elapsed horizon $t_1 - t_0$. When $t_0 > 0$ and $t_1 \to t_0^+$, $\beta(r, t_1)$ does not reflect zero elapsed time unless $\beta$ is rescaled depending on $t_0$.
- **Formalization resolution**: [`Observer.lean`](Papers/arxiv_2211_11258/Observer.lean) proves both the uniform elapsed-time bound `observer_iss_error_bound` with $\beta(\|x(t_0) - \hat{x}(t_0)\|, t_1 - t_0)$ and the fixed-$t_0$ rescaled bound `observer_iss_error_bound_fixed_t0` with $\beta_{t_0}(\|x(t_0) - \hat{x}(t_0)\|, t_1)$ for any fixed $t_0 \in \mathbb{R}$.

### 4. Non-Degeneracy Condition for Kalman Observability of SIDHER `(A, C)`

- **Source location**: `arXiv_-_01Apr23.tex`, Section 6.1, line 615 ("Note that $(A, C)$ is an observable pair.").
- **Note**: Section 6.1 states unconditionally that the linearized SIDHER pair $(A, C)$ is observable. In fact, $(A, C)$ is Kalman observable if and only if $\nu \neq 0 \wedge (\tau \neq 0 \vee \lambda \neq 0)$: when $\nu = 0$, the vector $v = (1, 0, 0, 0, 0, -1)^\top$ satisfies $Cv = 0$ and $Av = -\lambda v$, so $CA^k v = 0$ for all $k \ge 0$; similarly, when $\tau = \lambda = 0$, $v = (0, 1, 0, 0, 0, -1)^\top$ satisfies $Cv = 0$ and $Av = -\gamma v$.
- **Formalization resolution**: `Papers.arxiv_2211_11258.isObservable_sidher_iff` in [`SidherModel.lean`](Papers/arxiv_2211_11258/SidherModel.lean) proves the exact equivalence `Matrix.IsObservable (sidherA p) (sidherC p) ↔ p.ν ≠ 0 ∧ (p.τ ≠ 0 ∨ p.lam ≠ 0)`, confirms observability for both Table 3 parameter sets (`isObservable_sidher_trueParams`, `isObservable_sidher_estParams`), and constructs an admissible counterexample with $\nu = 0$ in `exists_unobservable_admissible_sidherParams`.

### 5. Missing $1/(t_1 - t_0)$ Normalization Factor in Section 6.2 Least-Squares Integrals

- **Source location**: `arXiv_-_01Apr23.tex`, Section 6.2, lines 643–646.
- **Note**: The continuous-time least-squares parameter formulas for $\hat{\rho}, \hat{\phi}, \hat{\sigma}, \hat{\xi}$ are printed as
  $$\hat{\rho} = \int_{t_0}^{t_1} \frac{\bar{y}_3(t)^\top \bar{y}_4(t)}{\bar{y}_3(t)^\top \bar{y}_3(t)} \, \mathrm{d}t$$
  (and analogously for $\hat{\phi}, \hat{\sigma}, \hat{\xi}$). Because the integrand is a pointwise ratio of scalar signals whose noiseless value is the constant $\rho$ whenever $y_3(t) = \mathrm{D}(t) \neq 0$, integrating without dividing by the interval length $t_1 - t_0$ yields $(t_1 - t_0)\rho$ (e.g., $30\rho$ for $[t_0, t_1] = [0, 30]$) rather than $\rho$.
- **Formalization resolution**: [`FeedbackPipeline.lean`](Papers/arxiv_2211_11258/FeedbackPipeline.lean) proves both `sidher_unnormalized_lsq_integral_eq` (showing that the unnormalized integral equals `(t₁ - t₀) * p.ρ` on noiseless trajectories with `y₃(t) ≠ 0`) and `sidher_normalized_lsq_integral_eq` (showing that multiplying by `(t₁ - t₀)⁻¹` recovers `p.ρ`).

## Source & Attribution

- **Title**: *Feedback Design for Devising Optimal Epidemic Control Policies*
- **Author(s)**: Muhammad Umar B. Niazi, Philip E. Paré, Karl H. Johansson
- **Copyright**: Copyright © 2022–2023 Muhammad Umar B. Niazi, Philip E. Paré, Karl H. Johansson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.11258 (`arXiv:2211.11258`, source file `arXiv_-_01Apr23.tex`); arXiv `math.OC` (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, system models, optimization problem formulations, identifiability and observability definitions, the semidefinite-programming robust observer stability result (Theorem 1) together with its input-to-state stability and asymptotic convergence proofs, the 6-compartment SIDHER and controlled SIR compartmental epidemic models, and the closed-loop optimal feedback pipeline from `arXiv_-_01Apr23.tex` are formalized and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, no custom axioms, and no external theorem axioms.

Five minor typographical or domain-quantifier discrepancies in the source TeX are documented—with formal Lean counterexamples and amended statements—in `## Formalization Notes`.

## Module Structure

All declarations are isolated inside `namespace Papers.arxiv_2211_11258` and exported through [`Papers/arxiv_2211_11258.lean`](Papers/arxiv_2211_11258/):

| Module | Source Sections | Key Formalized Contents |
|:--- |:--- |:--- |
| [`System.lean`](Papers/arxiv_2211_11258/System.lean) | Sections 1–4 (`Notations`, , , ) | Matrix symmetrization `symPart`, maximum singular value `sigmaMax`, `L^∞` essential supremum norm `signalLInfNorm`, generic nonlinear epidemic system `(1)` (`IsSystemTrajectoryOn`, `IsSystemCaratheodoryOn`), Jacobian singular-value Lipschitz characterization `(2)`–`(3)` (`IsOutputLipschitzOn`, `jacobianLipschitzConst`, `isOutputLipschitzOn_jacobianLipschitzConst`), uncertain data `(4)`, Section 3 optimization problems (`IsParamEstMinimizer`, `IsStateEstMinimizer`, `IsOptimalControl`), local identifiability and observability (`IsLocallyIdentifiable`, `IsLocallyObservable`), and Kalman observability bridge `isLocallyObservable_linear_of_isObservable`. |
| [`Observer.lean`](Papers/arxiv_2211_11258/Observer.lean) | Section 5 | Uncertain nonlinear system `(7)` (`IsUncertainTrajectoryOn`, `inducedModelUncertainty`, `inducedMeasurementNoise`), nonlinear observer `(8)` (`observerM`, `observerN`, `observerQ`, `IsObserverTrajectoryOn`), estimation error dynamics `(11)` (`observerEta`, `hasDerivWithinAt_observerEta`), observer synthesis SDP `(9)` (`lmi1Mat`, `lmi2Mat`, `lmi3Mat`, `IsObserverSDPFeasible`), and **Theorem 1** (`observer_iss_error_bound`, `observer_iss_error_bound_fixed_t0`, `observer_iss_error_bound_of_isOutputLipschitzOn`, `observer_asymptotic_convergence`). |
| [`SidherModel.lean`](Papers/arxiv_2211_11258/SidherModel.lean) | Section 2 Remark 1 & Section 6.1 | SIDHER parameters (`SidherParams`, Table 2 admissibility, Table 3 `sidherTrueParams` and `sidherEstParams`), 6-compartment ODE `sidherRHS`, state-space representation `(sidherA, sidherG, sidherH, sidherC, sidherNonlin)` and equivalence `isSidherTrajectoryOn_iff_isSystemTrajectoryOn`, total population conservation `(12)` and simplex forward invariance (`sidher_mem_massSimplex`), global trajectory existence and uniqueness (`existsUnique_sidher_sol_on_Icc`), exact Jacobian singular-value supremum `√5` (`jacobianLipschitzConst_sidherNonlin_eq`), exact Kalman observability criterion `ν ≠ 0 ∧ (τ ≠ 0 ∨ lam ≠ 0)` (`isObservable_sidher_iff`), and Remark 1 controlled SIR embedding (`sirRHS`, `sir_vector_form_eq`). |
| [`FeedbackPipeline.lean`](Papers/arxiv_2211_11258/FeedbackPipeline.lean) | Section 3 / Figure 1 & Section 6.2 | Closed-loop optimal feedback pipeline (`IsFeedbackControlPipeline`, `feedbackControlPipeline_initial_error_bound`), Section 6.2 SIDHER quadratic running cost (`sidherCostGamma`, `sidherCostLambda`, `sidherRunningCost`), admissible control box (`sidherOptControlBox`), state inequality constraints (`sidherStateBoundInequalities`), Section 6.2 least-squares parameter integral normalization analysis (`sidher_unnormalized_lsq_integral_eq`, `sidher_normalized_lsq_integral_eq`), and concrete non-vacuity witnesses (`witness_sdp_feasible_and_nonlinear_lipschitz`, `witness_observer_theorem_and_pipeline`). |
