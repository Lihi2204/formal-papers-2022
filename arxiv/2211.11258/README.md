# Feedback Design for Devising Optimal Epidemic Control Policies (`arXiv:2211.11258v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Muhammad Umar B. Niazi, Philip E. Paré, and Karl H. Johansson,
*Feedback Design for Devising Optimal Epidemic Control Policies*, `arXiv:2211.11258v2`.

## Formalization Notes

The notes below record five minor typographical, regularity, and domain-quantifier discrepancies identified in the compiled LaTeX source `arXiv_-_01Apr23.tex` of Muhammad Umar B. Niazi, Philip E. Paré, and Karl H. Johansson, *Feedback Design for Devising Optimal Epidemic Control Policies* (`arXiv:2211.11258v2`), together with the corresponding Lean 4 formalizations and counterexamples.

### 1. Matrix Symbol $\hat{G}$ in the $(2, 1)$ Block of LMI `(12b)` and Error Equation `(13)`

- **Source location**: `arXiv_-_01Apr23.tex`, Section 5, Equation `(12b)` (lines 398–401) and Proof of Theorem 5.1 (line 437).
- **Note**: The $(1, 2)$ block of LMI `(12b)` is written $(P - R\hat{C})\hat{G} \in \mathbb{R}^{n_x \times n_f}$ using the estimated input matrix $\hat{G} = G(\hat{\theta})$, whereas the $(2, 1)$ block is printed as $G^\top (P - R\hat{C})^\top$ using the unhatted $G$ instead of $\hat{G}^\top (P - R\hat{C})^\top$ (and similarly line 437 prints $N G \tilde{f}$ instead of $N \hat{G} \tilde{f}$). When $\hat{G}$ and $G$ differ (or have different column counts), the matrix fails to be symmetric (or well-typed).
- **Formalization resolution**: `Papers.arxiv_2211_11258.lmi1Mat` in [`Observer.lean`](Papers/arxiv_2211_11258/Observer.lean) defines the $(2, 1)$ block as `((P - R * Chat) * Ghat)ᵀ`, restoring symmetry (`isSymm_lmi1Mat`) as required for a negative-definite matrix inequality; `exists_not_isSymm_lmi1Mat_unhatted` exhibits the symmetry failure when $G$ is unhatted.

### 2. Global vs. Local-Domain Lipschitz Hypothesis in Theorem 5.1

- **Source location**: `arXiv_-_01Apr23.tex`, Section 2 Equation `(2)` (lines 183–186) and Section 5 Theorem 5.1 (lines 419–443).
- **Note**: Equation `(2)` states $\|f(Hx, u) - f(H\hat{x}, u)\| \le \ell \|Hx - H\hat{x}\|$ only for $x, \hat{x} \in \mathcal{X}$. However, in the error dynamics proof (line 440), Theorem 5.1 applies `(2)` to $\tilde{f}(t) = f(Hx(t), \bar{u}(t)) - f(q(t), \bar{u}(t))$, where $q(t) = H\hat{x}(t) + K(\bar{y}(t) - \hat{C}\hat{x}(t))$ depends on the arbitrary observer state $z(t)$, measurement noise $v(t)$, and gain $K$, and need not lie in $H\mathcal{X}$ even when $x(t) \in \mathcal{X}$. For general nonlinearities (such as bilinear terms outside a bounded box), a Lipschitz bound restricted to $H\mathcal{X}$ does not control $\|f(Hx, \bar{u}) - f(q, \bar{u})\|$ when $q \notin H\mathcal{X}$.
- **Formalization resolution**: [`Observer.lean`](Papers/arxiv_2211_11258/Observer.lean) proves Theorem 5.1 under `Papers.arxiv_2211_11258.IsGlobalFirstArgLipschitz f U_dom ℓ` (`observer_iss_error_bound`) and also provides the local-domain variant `observer_iss_error_bound_of_isOutputLipschitzOn` under `IsOutputLipschitzOn H f X_dom U_dom ℓ` when $x(t) \in X_{\mathrm{dom}}$ and $q(t) \in H(X_{\mathrm{dom}})$ along the trajectory. [`FeedbackPipeline.lean`](Papers/arxiv_2211_11258/FeedbackPipeline.lean) records the explicit counterexample `exists_counterexample_local_lipschitz_theorem1` showing the theorem fails under local-domain Lipschitzness alone when $q(t)$ exits $H(X_{\mathrm{dom}})$.

### 3. Time Argument $t_1 - t_0$ vs. $t_1$ and Noise Regularity in Theorem 5.1

- **Source location**: `arXiv_-_01Apr23.tex`, Section 1 `Notations` (line 155) and Section 5 Theorem 5.1 (lines 419–425).
- **Note**:
  1. Theorem 5.1 writes the transient decay term as $\beta(\|x(t_0) - \hat{x}(t_0)\|, t_1)$ with $t_1$ instead of the elapsed horizon $t_1 - t_0$. When $t_0 > 0$ and $t_1 \to t_0^+$, $\beta(r, t_1)$ cannot hold uniformly in $t_0$ without replacing $t_1$ by $t_1 - t_0$ (or letting $\beta$ depend on $t_0$).
  2. Theorem 5.1 assumes $v, w \in \mathcal{L}^\infty_{[t_0, t_1]}$ (`signalLInfNorm`, defined via Lebesgue essential supremum), whereas the observer reconstruction $\hat{x}(t) = z(t) + L\bar{y}(t)$ evaluates $v(t)$ pointwise at the endpoints $t_0$ and $t_1$. Modifying $v$ on a Lebesgue null set $\{t_0, t_1\}$ leaves $\|v\|_{\mathcal{L}^\infty_{[t_0, t_1]}}$ unchanged while making $\|x(t_1) - \hat{x}(t_1)\|$ arbitrarily large unless $v$ is continuous on $[t_0, t_1]$.
  3. Notice also that $0 < \ell$ is part of SDP feasibility `(12c)` via $-\ell^{-2} I$, while the degenerate $n_x = 0$ case holds trivially by subsingleton without an extra $0 < n_x$ hypothesis.
- **Formalization resolution**: [`Observer.lean`](Papers/arxiv_2211_11258/Observer.lean) proves both the uniform elapsed-time bound `observer_iss_error_bound` with $\beta(\|x(t_0) - \hat{x}(t_0)\|, t_1 - t_0)$ and the fixed-$t_0$ rescaled bound `observer_iss_error_bound_fixed_t0` with $\beta_{t_0}(\|x(t_0) - \hat{x}(t_0)\|, t_1)$ under the explicit regularity hypotheses `ContinuousOn v (Icc t₀ t₁)` and `MemLp w ∞ (volume.restrict (Icc t₀ t₁))`. [`FeedbackPipeline.lean`](Papers/arxiv_2211_11258/FeedbackPipeline.lean) formalizes counterexamples `not_uniform_beta_t1_theorem1` (ruling out a uniform $\beta(\cdot, t_1)$ bound) and `exists_counterexample_discontinuous_noise_theorem1` (ruling out the estimate for discontinuous $v \in \mathcal{L}^\infty$).

### 4. Non-Degeneracy Condition for Kalman Observability of SIDHER `(A, C)`

- **Source location**: `arXiv_-_01Apr23.tex`, Section 6.1, line 615 ("Note that $(A, C)$ is an observable pair.").
- **Note**: Section 6.1 states unconditionally that the linearized SIDHER pair $(A, C)$ is observable. In fact, $(A, C)$ is Kalman observable if and only if $\nu \neq 0 \wedge (\tau \neq 0 \vee \lambda \neq 0)$: when $\nu = 0$, the vector $v = (1, 0, 0, 0, 0, -1)^\top$ satisfies $Cv = 0$ and $Av = -\lambda v$, so $CA^k v = 0$ for all $k \ge 0$; similarly, when $\tau = \lambda = 0$, $v = (0, 1, 0, 0, 0, -1)^\top$ satisfies $Cv = 0$ and $Av = -\gamma v$.
- **Formalization resolution**: `Papers.arxiv_2211_11258.isObservable_sidher_iff` in [`SidherModel.lean`](Papers/arxiv_2211_11258/SidherModel.lean) proves the exact equivalence `Matrix.IsObservable (sidherA p) (sidherC p) ↔ p.ν ≠ 0 ∧ (p.τ ≠ 0 ∨ p.lam ≠ 0)`, confirms observability for both Table 3 parameter sets (`isObservable_sidher_trueParams`, `isObservable_sidher_estParams`), and constructs admissible counterexamples in both degenerate regimes (`exists_unobservable_admissible_sidherParams` for $\nu = 0$ and `exists_unobservable_admissible_sidherParams_tau_lam_zero` for $\tau = \lambda = 0$).

### 5. Missing $1/(t_1 - t_0)$ Normalization Factor in Section 6.2 Least-Squares Integrals

- **Source location**: `arXiv_-_01Apr23.tex`, Section 6.2, lines 643–646.
- **Note**: The continuous-time least-squares parameter formulas for $\hat{\rho}, \hat{\phi}, \hat{\sigma}, \hat{\xi}$ are printed as
  $$\hat{\rho} = \int_{t_0}^{t_1} \frac{\bar{y}_3(t)^\top \bar{y}_4(t)}{\bar{y}_3(t)^\top \bar{y}_3(t)} \, \mathrm{d}t$$
  (and analogously for $\hat{\phi}, \hat{\sigma}, \hat{\xi}$). Because the integrand is a pointwise ratio of scalar signals whose noiseless value is the constant $\rho$ whenever $y_3(t) = \mathrm{D}(t) \neq 0$, integrating without dividing by the interval length $t_1 - t_0$ yields $(t_1 - t_0)\rho$ (e.g., $30\rho$ for $[t_0, t_1] = [0, 30]$) rather than $\rho$.
- **Formalization resolution**: [`FeedbackPipeline.lean`](Papers/arxiv_2211_11258/FeedbackPipeline.lean) proves both the unnormalized integral identities (`sidher_unnormalized_lsq_integral_eq`, `_phi_`, `_sigma_`, `_xi_`, showing that the printed integrals equal `(t₁ - t₀) * p.{ρ, φ, σ, ξ}` on noiseless trajectories) and the normalized identities (`sidher_normalized_lsq_integral_eq`, `_phi_`, `_sigma_`, `_xi_`, showing that multiplying by `(t₁ - t₀)⁻¹` recovers `p.{ρ, φ, σ, ξ}`).

## Source & Attribution

- **Title**: *Feedback Design for Devising Optimal Epidemic Control Policies*
- **Author(s)**: Muhammad Umar B. Niazi, Philip E. Paré, Karl H. Johansson
- **Copyright**: Copyright © 2022–2023 Muhammad Umar B. Niazi, Philip E. Paré, Karl H. Johansson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.11258 (`arXiv:2211.11258v2`, source file `arXiv_-_01Apr23.tex`); arXiv `math.OC` (2022, updated April 2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, system models, optimization problem formulations, identifiability and observability definitions, the semidefinite-programming robust observer stability result (Theorem 5.1) together with its input-to-state stability and asymptotic convergence proofs, the 6-compartment SIDHER and controlled SIR compartmental epidemic models, and the closed-loop optimal feedback pipeline from `arXiv_-_01Apr23.tex` (`arXiv:2211.11258v2`) are formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no custom or external theorem axioms.

Five minor typographical, regularity, and domain-quantifier discrepancies in the source TeX are documented—with formal Lean counterexamples and amended statements—in `## Formalization Notes`.

## Module Structure

All declarations live in `namespace Papers.arxiv_2211_11258` across the four modules under [`Papers/arxiv_2211_11258/`](Papers/arxiv_2211_11258/):

| Module | Source Sections | Key Formalized Contents |
|:--- |:--- |:--- |
| [`System.lean`](Papers/arxiv_2211_11258/System.lean) | Sections 1–4 (`Notations`, Eqs. `(1)`–`(9)`) | Matrix symmetrization `symPart`, maximum singular value `sigmaMax`, `L^∞` essential supremum norm `signalLInfNorm`, generic nonlinear epidemic system `(1)` (`IsSystemTrajectoryOn`, `IsSystemCaratheodoryOn`), Jacobian singular-value Lipschitz characterization `(2)`–`(3)` (`IsOutputLipschitzOn`, `jacobianLipschitzConst`, `isOutputLipschitzOn_jacobianLipschitzConst`), uncertain data `(4)`, Section 3 optimization problems `(5)`–`(9)` (`IsParamEstMinimizer`, `IsStateEstMinimizer`, `IsOptimalControl`), local identifiability and observability (`IsLocallyIdentifiable`, `IsLocallyObservable`), and Kalman observability bridge `isLocallyObservable_linear_of_isObservable`. |
| [`Observer.lean`](Papers/arxiv_2211_11258/Observer.lean) | Section 5 (Eqs. `(10)`–`(13)`, Theorem 5.1) | Uncertain nonlinear system `(10)` (`IsUncertainTrajectoryOn`, `inducedModelUncertainty`, `inducedMeasurementNoise`), nonlinear observer `(11)` (`observerM`, `observerN`, `observerQ`, `IsObserverTrajectoryOn`), estimation error dynamics `(13)` (`observerEta`, `hasDerivWithinAt_observerEta`), observer synthesis SDP `(12)` (`lmi1Mat`, `exists_not_isSymm_lmi1Mat_unhatted`, `lmi2Mat`, `lmi3Mat`, `IsObserverSDPFeasible`), and **Theorem 5.1** (`observer_iss_error_bound`, `observer_iss_error_bound_fixed_t0`, `observer_iss_error_bound_of_isOutputLipschitzOn`, `observer_asymptotic_convergence`). |
| [`SidherModel.lean`](Papers/arxiv_2211_11258/SidherModel.lean) | Section 2 Remark 2.1 & Section 6.1 (Eqs. `(14)`–`(15)`) | SIDHER parameters (`SidherParams`, Table 2 admissibility, Table 3 `sidherTrueParams` and `sidherEstParams`), 6-compartment ODE `sidherRHS`, state-space representation `(sidherA, sidherG, sidherH, sidherC, sidherNonlin)` and equivalence `isSidherTrajectoryOn_iff_isSystemTrajectoryOn`, total population conservation `(15)` and simplex forward invariance (`sidher_mem_massSimplex`), global trajectory existence and uniqueness (`existsUnique_sidher_sol_on_Icc`), exact Jacobian singular-value supremum `√5` (`jacobianLipschitzConst_sidherNonlin_eq`), exact Kalman observability criterion `ν ≠ 0 ∧ (τ ≠ 0 ∨ lam ≠ 0)` (`isObservable_sidher_iff`, `exists_unobservable_admissible_sidherParams`, `exists_unobservable_admissible_sidherParams_tau_lam_zero`), and Remark 2.1 controlled SIR embedding (`sirRHS`, `sir_vector_form_eq`). |
| [`FeedbackPipeline.lean`](Papers/arxiv_2211_11258/FeedbackPipeline.lean) | Section 3 / Figure 1 & Section 6.2 | Closed-loop optimal feedback pipeline (`IsFeedbackControlPipeline`, `feedbackControlPipeline_initial_error_bound`), Section 6.2 SIDHER quadratic running cost (`sidherCostGamma`, `sidherCostLambda`, `sidherRunningCost`), admissible control box (`sidherOptControlBox`), state inequality constraints (`sidherStateBoundInequalities`, `sidherStateBoundInequalities_le_zero_iff`), Section 6.2 least-squares parameter integral normalization analysis (`sidher_unnormalized_lsq_{integral,phi_integral,sigma_integral,xi_integral}_eq`, `sidher_normalized_lsq_{integral,phi_integral,sigma_integral,xi_integral}_eq`), non-vacuity witnesses (`witness_sdp_feasible_and_nonlinear_lipschitz`, `witness_observer_theorem_and_pipeline`), and Theorem 5.1 counterexamples (`exists_counterexample_local_lipschitz_theorem1`, `not_uniform_beta_t1_theorem1`, `exists_counterexample_discontinuous_noise_theorem1`). |
