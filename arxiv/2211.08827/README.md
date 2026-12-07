# Formalization of `arXiv:2211.08827`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Title:** *Adaptive observer for a nonlinear system with partially unknown state matrix and delayed measurements*
**Authors:** Olga Kozachek, Alexey Bobtsov, and Nikolay Nikolaev (2022)
**Source:** [arXiv:2211.08827v1](https://arxiv.org/abs/2211.08827) (2022-11-16)
**Modules:** `Papers/arxiv_2211_08827/*.lean`

## Formalization Notes

Paper: Olga Kozachek, Alexey Bobtsov, and Nikolay Nikolaev, *"Adaptive observer for a nonlinear system with partially unknown state matrix and delayed measurements"*, [arXiv:2211.08827](https://arxiv.org/abs/2211.08827) (`2022-11-16`, `ifacconf.tex`).

This note records eight statement discrepancies in the compiled source `ifacconf.tex` together with their compiling Lean counterexamples and amended formulations, minor typographical notes, and explicit statements (with necessity counterexamples and joint non-vacuity witnesses) of implicit identifiability, boundedness, and persistent excitation hypotheses.

---

### 1. Sign Discrepancy in the Filtered Output $q_j$ (Section 3.2)

### Source Context

In `ifacconf.tex` lines 294–296, the linear regression target $q_j$ is written as
$$q_j = \frac{\lambda_1^3 p^3}{(p + \lambda_1)^3} \xi_j + \frac{\lambda_1^3 p^2}{(p + \lambda_1)^3} \beta_j(x_d),$$
intended to match $q_j = \varphi_j v_j$ (`ifacconf.tex` line 289) derived from (25) (line 282).

### Mathematical Analysis

From (25):
$$\frac{\lambda_1^3 p^2}{(p+\lambda_1)^3}(\dot{\xi}_j - \beta_j(x_d)) = -\omega_j^2 \frac{\lambda_1^3}{(p+\lambda_1)^3}(\dot{\xi}_j - \beta_j(x_d)),$$
moving the $\beta_j$ term on the left-hand side into $q_j$ leaves a minus sign:
$$q_j = \frac{\lambda_1^3 p^3}{(p + \lambda_1)^3} \xi_j - \frac{\lambda_1^3 p^2}{(p + \lambda_1)^3} \beta_j(x_d).$$
With the printed `+` sign, whenever the $\beta_j$ filter term is nonzero, the regression relation $q_j = \varphi_j v_j$ fails even in steady state.

### Lean Witness and Amended Form

- Counterexample (`Papers/arxiv_2211_08827/FreqEstimator.lean`): `Papers.arxiv_2211_08827.exists_counterexample_threeStageOutputPlus` constructs a 1D delayed plant satisfying Assumptions 1–4 with exact steady-state harmonic filters on `[d, \infty)`, proves `threeStageOutput = threeStageRegressor * \omega^2` everywhere on `[d, \infty)`, and disproves `threeStageOutputPlus = threeStageRegressor * \omega^2`.
- Amended definition: `Papers.arxiv_2211_08827.threeStageOutput` (with `-`).

---

### 2. Omitted Filter Transient and Pre-Delay Integration Bound (Section 3.2)

### Source Context

In `ifacconf.tex` lines 289 and 329–347, the filtered relation is stated as exact $q_j = \varphi_j v_j$ (without transient), and the error trajectories are written as
$$\tilde{v}_j(t) = \tilde{v}_{j0} e^{-\gamma_{1j} \int_0^t \varphi_j^2 d\tau}.$$

### Mathematical Analysis

1. Because the cascaded LTI filters start on $[t_0, \infty)$ (with $t_0 \ge d$) from arbitrary initial filter states rather than steady-state harmonic values, the algebraic identity has an exponentially decaying initial-condition residual $\delta_j(t)$: $q_j(t) - \varphi_j(t) \omega_j^2 = \delta_j(t)$, where $|\delta_j(t)|$ decays at rate $e^{-\lambda_1 (t - t_0)/2}$.
2. Because the delayed output $y(t) = x(t - d)$ requires $\phi(t) = t - d \ge 0$, the plant-based signals $\xi_j$ and $\beta_j$ are only formed for $t \ge d$, so integration begins at $t_0 \ge d$ rather than $0$.

### Lean Witness and Amended Form

- Counterexample (`Papers/arxiv_2211_08827/FreqEstimator.lean`): `Papers.arxiv_2211_08827.exists_counterexample_zero_transient_linear_regression` constructs a genuine 1D delayed plant satisfying Assumptions 1–4 with nonvanishing $\theta$ and zero-initialized 3-stage filters at $t = d$, showing `threeStageOutput \ne threeStageRegressor * \omega^2` at $t = d$.
- Amended results: `Papers.arxiv_2211_08827.threeStageOutput_sub_mul_sq_exp_decay` and `Papers.arxiv_2211_08827.freqEstimator_exp_convergence`.

---

### 3. Omitted Low-Pass Filter on the Regressor RHS in Section 3.3

### Source Context

In `ifacconf.tex` lines 391 and (42) (lines 411–416), after applying $\frac{\lambda_2}{p+\lambda_2}$ to $\dot{x}_d = f_d + \sum_{i=1}^n a_i^\top \chi_i Q_i x_d$, the linear regression is written as
$$\mathcal{Y} = \sum_{i=1}^n \left[a_{i1} \chi_{i1} \psi_i + a_{i2} \chi_{i2} \psi_i\right].$$

### Mathematical Analysis

Applying the first-order filter $\frac{\lambda_2}{p+\lambda_2}$ to both sides of the delayed plant ODE gives
$$\mathcal{Y}(t) = \frac{\lambda_2}{p+\lambda_2}\!\left(\sum_{i=1}^n \eta_i Q_i y\right)(t) + \delta_{\mathcal{Y}}(t),$$
so each regressor term $\chi_{i1}\psi_i$ and $\chi_{i2}\psi_i$ must also pass through $\frac{\lambda_2}{p+\lambda_2}$ (up to an exponentially decaying transient). Omitting the filter on the right-hand side makes the identity false even when $f = 0$ and for every filter initialization.

### Lean Witness and Amended Form

- Counterexample (`Papers/arxiv_2211_08827/ParamObserver.lean`): `Papers.arxiv_2211_08827.exists_counterexample_unfiltered_lin_reg` constructs a genuine 1D delayed plant satisfying Assumptions 1–4 with $f \equiv 0$ and nonvanishing harmonic parameter $\theta$, proving that for every pair of first-order filter solutions $(z_x, z_f)$ on $[d, \infty)$, `filteredStateOutput` differs from the unfiltered vector sum at some $t \ge d$ and their difference fails to converge to $0$.
- Amended form: `Papers.arxiv_2211_08827.hasDerivWithinAt_filteredStateOutput` and `Papers.arxiv_2211_08827.eq_filteredRegressor_exact_freq`.

---

### 4. Non-Diagonal $Q_i$ Decoupling in Section 3.3

### Source Context

In `ifacconf.tex` lines 419–432, Assumption 2 is claimed to decouple each scalar component equation of (42) into
$$\mathcal{Y}_i = \mathcal{A}_i^\top \Phi_i, \qquad \Phi_i = \begin{bmatrix} \chi_{i1}\psi_{i1} \\ \chi_{i2}\psi_{i2} \end{bmatrix}.$$

### Mathematical Analysis

Assumption 2 guarantees $Q_i Q_j = 0$ ($j \neq i$), $Q_i^\top = Q_i$, and $Q_i^2 = k Q_i$, not that each $Q_i$ is diagonal. For non-diagonal symmetric orthogonal scaled projections satisfying Assumptions 1–4, the $i$-th coordinate $\mathcal{Y}_i$ can mix multiple components $\psi_j$ ($j \neq i$), and $\psi_{i1}$ need not match the second coordinate $\psi_{i2}$. Multiplying the vector equation on the left by the matrix $Q_i$ annihilates all cross-terms $Q_i Q_j = 0$ ($j \neq i$) and scales the $i$-th term via $Q_i^2 = k Q_i$, yielding an exact $n \times 2$ DREM regression system for every family satisfying Assumption 2.

### Lean Witness and Amended Form

- Counterexample (`Papers/arxiv_2211_08827/ParamObserver.lean`): `Papers.arxiv_2211_08827.exists_counterexample_non_diagonal_Q_lin_reg` constructs a genuine 2D delayed plant satisfying Assumptions 1–4 with non-diagonal $Q_0 = \begin{bmatrix}1 & 1\\ 1 & 1\end{bmatrix}$, $Q_1 = \begin{bmatrix}1 & -1\\ -1 & 1\end{bmatrix}$ ($k = 2$, $Q_0 Q_1 = 0$, $y^\top Q_i y > 0$) and nonvanishing harmonic parameters, refuting both the literal `ifacconf.tex` lines 428–431 and typo-corrected coordinatewise formulas at a non-degenerate time $t > d$ as well as asymptotic convergence of the filtered 0-th coordinate $\mathcal{Y}_0(t)$ to $((1/2)\Phi_0(t)a_0)_0$ for every filtered realization.
- Amended form: `Papers.arxiv_2211_08827.hasDerivWithinAt_proj_filteredStateOutput`.

---

### 5. Non-Causal Shifted Evaluation $\hat{\eta}_i(t + d)$ (Section 3.3)

### Source Context

In `ifacconf.tex` line 456, the time-varying parameter estimate is written as
$$\hat{\theta}_i(t) = \hat{\eta}_i(t + d) = \hat{a}_{i1}\sin(\hat{\omega}_i t) + \hat{a}_{i2}\cos(\hat{\omega}_i t).$$

### Mathematical Analysis

Because the DREM estimates $\hat{a}_i(t)$ and frequency estimates $\hat{\omega}_i(t)$ vary with time $t$, evaluating $\hat{\eta}_i$ at the future time $t + d$ is non-causal (it depends on $\hat{a}_i(t+d)$ and $\hat{\omega}_i(t+d)$) and differs numerically from using the current estimates $\hat{a}_i(t)$ and $\hat{\omega}_i(t)$ directly in $\hat{a}_{i1}(t)\sin(\hat{\omega}_i(t) t) + \hat{a}_{i2}(t)\cos(\hat{\omega}_i(t) t)$.

### Lean Witness and Amended Form

- Counterexample (`Papers/arxiv_2211_08827/ParamObserver.lean`): `Papers.arxiv_2211_08827.exists_counterexample_noncausal_thetaEst`.
- Amended definition and convergence theorem: `Papers.arxiv_2211_08827.thetaEst` and `Papers.arxiv_2211_08827.drem_paramObserver_exp_convergence`.

---

### 6. Error Dynamics Matrix in Section 3.4

### Source Context

In `ifacconf.tex` line 527, under certainty equivalence $\hat{\theta}(t) = \theta(t)$, the error dynamics for $e(t) = x(t) - \xi(t)$ is written as
$$\dot{e}(t) = \left(A(t) - \theta(t) I_n\right) e(t).$$

### Mathematical Analysis

Subtracting (49a) (with $+\sum_{i=1}^n \hat{\theta}_i(t) Q_i \xi(t)$) from (1) under Assumption 4 and $\hat{\theta}_i = \theta_i$ gives
$$\dot{e}(t) = \left(A(y(t), u(t)) + \sum_{i=1}^n \theta_i(t) Q_i\right) e(t).$$
The printed expression replaces $+\sum_{i=1}^n \theta_i(t) Q_i$ by $-\theta(t) I_n$, which differs in both sign and matrix structure.

### Lean Witness and Amended Form

- Counterexample (`Papers/arxiv_2211_08827/StateObserver.lean`): `Papers.arxiv_2211_08827.exists_counterexample_scalar_error_ode`.
- Amended theorem: `Papers.arxiv_2211_08827.hasDerivWithinAt_error_of_plant`.

---

### 7. Missing Excitation Condition for Finite-Time FCT-GPEBO Recovery (Section 3.4)

### Source Context

In `ifacconf.tex` line 516, after defining the FCT-GPEBO equations (49)–(54), the text states unconditionally:
> Then $\hat{x}(t) = x(t),\; \forall t \ge t_c,$ for some $t_c \in (0, \infty)$.

### Mathematical Analysis

In `initErrorEstFT`, exact state recovery requires the clipping condition $w(t) \le 1 - \mu$ to activate, which by $\dot{w} = -\gamma_3 \mathcal{P}^2 w$ ($w(t_0) = 1$) occurs if and only if
$$\int_{t_0}^{t_c} \mathcal{P}(\tau)^2 \, d\tau \ge \frac{-\ln(1 - \mu)}{\gamma_3}.$$
When the closed-loop system decays fast enough that $\mathcal{P}(\tau) = \det(\Phi_A(\tau - d))$ is square-integrable with $\int_{t_0}^{\infty} \mathcal{P}(\tau)^2 d\tau < -\ln(1-\mu)/\gamma_3$, we have $w(t) > 1 - \mu$ and $w_c(t) = 1 - \mu$ for all $t \ge t_0$. Whenever additionally $e(0) \ne 0$ and $\hat{e}(t_0) = 0$, the estimate satisfies $\hat{x}(t) - \xi(t) = \frac{1 - w(t)}{\mu} \Phi_A(t) e(0) \ne x(t) - \xi(t)$ for every $t \ge t_0$.

### Lean Witness and Amended Form

- Counterexample (`Papers/arxiv_2211_08827/StateObserver.lean`): `Papers.arxiv_2211_08827.exists_counterexample_unconditional_fctGpebo_recovery` builds a 2D delayed plant with $\mathrm{tr}(A + \sum \theta_i Q_i) \le -10$ so $\int_2^t \mathcal{P}^2 < 1/20 < \ln 2$ and $\hat{x}(t) \ne x(t)$ for all $t \ge 2$.
- Amended theorems: `Papers.arxiv_2211_08827.fctGpebo_exact_recovery_of_integral_ge` and `Papers.arxiv_2211_08827.fctGpebo_finite_time_recovery_of_pe`.

---

### 8. Pre-Delay Initialization $w(0) = 1$ in FCT-GPEBO (Section 3.4)

### Source Context

In `ifacconf.tex` lines 488–508, $\mathcal{R}(t) := \mathrm{adj}(\Phi_A(t - d)) g(t)$, $\mathcal{P}(t) := \det(\Phi_A(t - d))$, and $w(0) = 1$ start from $t = 0$.

### Mathematical Analysis

Because $\phi(t) = t - d$ is only nonnegative for $t \ge d$, the delayed measurement $y(t) = x(t - d)$ and error signal $g(t) = y(t) - \xi(t - d)$ satisfy $g(t) = \Phi_A(t - d) e(0)$ on $[d, \infty)$, whereas for $t \in [0, d)$ the delayed time $t - d$ precedes the initial time $0$. Starting the FCT-GPEBO gradient/weight estimator at $t_0 \ge d$ (matching the simulation protocol described in `ifacconf.tex` line 593) avoids evaluating the regression before the delay window elapses.

### Lean Witness and Amended Form

- Counterexample (`Papers/arxiv_2211_08827/StateObserver.lean`): `Papers.arxiv_2211_08827.exists_counterexample_gpebo_zero_init_before_delay` constructs a genuine 1D delayed plant satisfying Assumptions 1–4 with causal pre-delay output $y(t) = 0$ ($t < d$), causal pre-history $\xi(t) = 0$ ($t \le 0$), $x(0) \neq 0$, and linked closed-loop $(\xi, \Phi_A)$ dynamics, showing $g(0) \neq \Phi_A(-d) e(0)$.
- Amended theorem: causal initialization at $t_0 \ge d$ in `Papers.arxiv_2211_08827.fctGpebo_exact_recovery_of_integral_ge`.

---

### 9. Minor Notational and Typographical Notes in `ifacconf.tex`

1. **Author name** (line 105): printed as `Nikolaev Nikolaev` (listed as `Nikolay Nikolaev` on arXiv).
2. **Vector field phrasing** (line 139): prose calls $f(x(t), u(t)) \in \mathbb{R}^n$ and $C(t) \in \mathbb{R}^{n \times n}$ "known matrices", whereas $f$ takes values in $\mathbb{R}^n$.
3. **Forced positivity of $k$** (Assumption 2, line 173): only $k \in \mathbb{Z}$ is assumed explicitly, though Assumption 3 ($y^\top Q_i y > 0$) together with $n \ge 1$ forces $k > 0$ (proved in `Papers.arxiv_2211_08827.pos_of_isOrthogonalScaledProjFamily_of_isQuadFormPositiveOn`).
4. **Parenthesis in $f_d$** (line 214): $f_d = f(x_d, u(\phi(t))$ drops a closing parenthesis.
5. **Variable typos in Section 3.2** (lines 282, 310, 329–330, 340, 344): $\omega$ for $\omega_j$; $\hat{k}_j$ for $\hat{v}_j$; $\tilde{v}_j$ for $\hat{v}_j$ on line 329; $v$ for $v_j$.
6. **Subscript typos in Sections 3.3–3.4** (lines 355, 437, 506, 591): $\omega_j$ for $\omega_i$ (line 355); $\lambda$ for $\lambda_3$ in $\dot{\Omega}_i$ (line 437); $\gamma$ for $\gamma_3$ in $\dot{w}$ (line 506); $\theta$ for $\omega_1, \omega_2$ in caption prose (line 591).

---

### 10. Implicit Identifiability, Boundedness, and Persistent Excitation Hypotheses

1. **Frequency identifiability in Section 3.2** (`freqEstimator_exp_convergence`, `freqEstimator_tendsto`, `freqAndParamObserver_exp_convergence`): require $a_{1j}^2 + a_{2j}^2 > 0$ so that $\theta_j \not\equiv 0$ and the frequency $\omega_j$ is identifiable from the filtered regressor $\varphi_j$. Necessity is proved in `Papers.arxiv_2211_08827.exists_counterexample_zero_amplitude_freqEstimator` (`Papers/arxiv_2211_08827/FreqEstimator.lean`), and joint non-vacuity is witnessed by `Papers.arxiv_2211_08827.exists_freqEstimator_convergence_witness`.
2. **Output boundedness and DREM excitation in Section 3.3** (`drem_paramObserver_exp_convergence`, `freqAndParamObserver_exp_convergence`): require uniform boundedness $\|y(t)\| \le B_y$ for $t \ge d$ (aligning with the boundedness convention in `ifacconf.tex` line 139 so the filtered regressor $\Phi_i$ and frequency-mismatch perturbation stay bounded and exponentially decaying) and persistent excitation of $\Delta_i^2 = \det(\Omega_i)^2$ on $[t_1, \infty)$ for $t_1 \ge d$ (standard DREM excitation condition for exponential convergence of $\dot{\hat{\mathcal{A}}}_i = -\gamma_2 \Delta_i(\Delta_i \hat{\mathcal{A}}_i - \mathcal{Z}_i)$). Necessity of excitation on $\Delta_i^2$ even on a globally stable plant with bounded output and exact frequency is proved in `Papers.arxiv_2211_08827.exists_counterexample_unexcited_drem_paramObserver`, and joint non-vacuity of all Section 3.2/3.3 hypotheses (with constant $\Delta_0(t) = 1/20$) is witnessed in `Papers.arxiv_2211_08827.exists_drem_paramObserver_witness` (`Papers/arxiv_2211_08827/ParamObserverExamples.lean`).
3. **Section 4 input parameterization** (`simAOfInput`, `sim_existsUnique_plant_traj`): expresses $A(y, u)$ directly in terms of $u(t) = 2\sin t$ via $\sin t = u/2$ and $\cos(2t) = 1 - u^2/2$ (`simAOfInput_simU`) so that `IsDelayedPlantSolOn` uses `u := simU` directly.

## Source & Attribution

- **Title**: *Adaptive observer for a nonlinear system with partially unknown state matrix and delayed measurements*
- **Author(s)**: Olga Kozachek, Alexey Bobtsov, and Nikolay Nikolaev (spelled `Nikolaev Nikolaev` in `ifacconf.tex` line 105; listed as `Nikolay Nikolaev` on arXiv)
- **Source**: [https://arxiv.org/abs/2211.08827](https://arxiv.org/abs/2211.08827) (`arXiv:2211.08827v1`, 2022-11-16)
- **Copyright**: Copyright © 2022 the author(s) (Olga Kozachek, Alexey Bobtsov, and Nikolay Nikolaev; retained under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2211_08827/*.lean`) and accompanying [Formalization Notes](#formalization-notes) are a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, derivations, and observer results were translated into Lean 4 declarations with machine-checked proofs (with statement discrepancies recorded and formalized in `## Formalization Notes`). Original paper source files are not redistributed here. Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Overview & Scope

This directory contains a `sorry`-free Lean 4 formalization of `arXiv:2211.08827v1` (`ifacconf.tex`) under standard Lean axioms, using `Mathlib`, `TauCeti`, and `PaperLib` calculus, matrix ODE, and filter foundations:

- **Section 3.2 (Frequency estimator)**: assumes delay $d \ge 0$, positive gains $\lambda_1 > 0$, $\gamma_1 > 0$, and nonvanishing $j$-th harmonic amplitude ($a_1^2 + a_2^2 > 0$), explicitly tracking the 3-stage filter initial-condition transient $\delta_j$ (`freqEstimator_exp_convergence`, `freqEstimator_tendsto`, with non-vacuity witness `exists_freqEstimator_convergence_witness` and zero-amplitude necessity counterexample `exists_counterexample_zero_amplitude_freqEstimator`).
- **Section 3.3 (DREM parameter observer)**: proves exponential convergence of $\hat{a}_i$, $\hat{\eta}_i$, and causal $\hat{\theta}_i$ under bounded output $y$ on $[d, \infty)$, persistent excitation of $\Delta_i^2$, and $Q_i$-projection decoupling (`drem_paramObserver_exp_convergence`), coupled end-to-end with Section 3.2 (`freqAndParamObserver_exp_convergence`), with non-vacuity witness `exists_drem_paramObserver_witness` and unexcited necessity counterexample `exists_counterexample_unexcited_drem_paramObserver`.
- **Section 3.4 (FCT-GPEBO state observer)**: proves finite-time exact state recovery $\hat{x}(t) = x(t)$ on $[t_c, \infty)$ under **certainty equivalence** ($\hat{\theta}_i = \theta_i$) and sufficient excitation ($\int_{t_0}^{t_c} \mathcal{P}(\tau)^2 d\tau \ge -\ln(1-\mu)/\gamma_3$ in `fctGpebo_exact_recovery_of_integral_ge`, or persistent excitation of $\mathcal{P}^2$ in `fctGpebo_finite_time_recovery_of_pe`), with the estimator initialized causally at $t_0 \ge d$. An unconditional closed-loop proof for $\hat{\theta}_i \ne \theta_i$ is not claimed.
- **Section 4 (Simulation plant)**: models the exact $2 \times 2$ simulation matrices (`simA`, `simAOfInput`), input `simU`, projections `simQ`, sinusoidal parameters `simTheta`, and initial conditions `simInit`, proves global trajectory existence and uniqueness (`sim_existsUnique_plant_traj`), and exhibits an intended-domain 2D witness satisfying all FCT-GPEBO recovery hypotheses simultaneously (`exists_fctGpebo_finiteTimeRecovery_witness`). Note that the `.eps` figure files referenced in `ifacconf.tex` lines 596–674 are absent from the source archive.

## Build

```bash
lake build
```

## Module Layout

| File | Scope |
|:--- |:--- |
| `Papers/arxiv_2211_08827/Plant.lean` | Delayed nonlinear plant `IsDelayedPlantSolOn`, harmonic parameters `IsHarmonicParam`, Assumptions 1–4, forced positivity $k > 0$, delayed coordinates $(x_d, u_d, f_d, \eta)$, quadratic energy $\Psi_j$, $\alpha_j$, $\beta_j$, $\xi_j = \ln \Psi_j$, and $\eta_j = (\dot{\xi}_j - \beta_j)/(2k)$ on $[d, \infty)$. |
| `Papers/arxiv_2211_08827/DampingODE.lean` | Damped inhomogeneous linear ODEs `dampedLinearSol` and uniqueness on $[t_0, \infty)$, first-order low-pass filter solutions, `IsPersistentlyExcitingOn`, exponential decay with exponentially perturbed forcing, 3-stage filter decay `threeStageHomSol`, and persistence of perturbed harmonics. |
| `Papers/arxiv_2211_08827/FreqEstimator.lean` | Causal 3-stage LTI filter regressor $\varphi_j$ and repaired output $q_j$, steady-state harmonic filter algebra, gradient convergence $\hat{v}_j \to \omega_j^2$, $\hat{\omega}_j = \sqrt{|\hat{v}_j|} \to \omega_j$, non-vacuity witness, and counterexamples for line 295 ($+$ vs $-$), lines 289, 329–344 (omitted transient and $\int_0^t$), and zero amplitude. |
| `Papers/arxiv_2211_08827/ParamObserver.lean` | First-order filtered regression $\mathcal{Y}$, general $Q_i$-projection decoupling under Assumption 2, DREM estimator $(\mathcal{Z}_i, \Delta_i, \dot{\hat{\mathcal{A}}}_i)$, causal $\hat{\eta}_i, \hat{\theta}_i$, exponential convergence theorems, and counterexamples for unfiltered regression, non-diagonal $Q_i$, and non-causal $\hat{\eta}_i(t+d)$. |
| `Papers/arxiv_2211_08827/ParamObserverExamples.lean` | Joint intended-domain non-vacuity witness (`exists_drem_paramObserver_witness`) for Sections 3.2–3.3 and unexcited DREM necessity counterexample (`exists_counterexample_unexcited_drem_paramObserver`). |
| `Papers/arxiv_2211_08827/StateObserver.lean` | Auxiliary GPEBO dynamics $(\xi, \Phi_A)$, closed-loop error ODE and uniqueness $e(t) = \Phi_A(t) e(0)$, delayed adjugate identity $\mathcal{R}(t) = \mathcal{P}(t) e(0)$, FCT-GPEBO recovery (`fctGpebo_exact_recovery_of_integral_ge`, `fctGpebo_finite_time_recovery_of_pe`), Section 4 ODE existence and witness, and Section 3.4 counterexamples. |
| `## Formalization Notes` | Formalization notes and compiling counterexamples for statement discrepancies and implicit hypotheses in `ifacconf.tex`. |

## Paper-to-Lean Correspondence

| Paper item (`arXiv:2211.08827v1`, `ifacconf.tex`) | Lean declaration(s) | Notes |
|:--- |:--- |:--- |
| Delay map $\phi(t) = t - d$ and plant (1), (2) | `Papers.arxiv_2211_08827.delayMap`, `Papers.arxiv_2211_08827.IsDelayedPlantSolOn` | Defined on `Set.Ici 0`; delay nonnegativity characterized in `delayMap_nonneg_iff`. |
| Harmonic parameter ODE (4) / (5) | `Papers.arxiv_2211_08827.IsHarmonicParam`, `Papers.arxiv_2211_08827.isHarmonicParam_iff_exists_sin_cos` | Equivalent to sinusoidal form $a_{1i}\sin(\omega_i t) + a_{2i}\cos(\omega_i t)$ with $\omega_i > 0$. |
| Assumptions 1–4 | `Papers.arxiv_2211_08827.output_eq_of_isDelayedPlantSolOn`, `Papers.arxiv_2211_08827.IsOrthogonalScaledProjFamily`, `Papers.arxiv_2211_08827.IsQuadFormPositiveOn`, `Papers.arxiv_2211_08827.IsAffineInStateForm` | Derives $k > 0$ via `pos_of_isOrthogonalScaledProjFamily_of_isQuadFormPositiveOn`. |
| Delayed transformations (13)–(22) | `Papers.arxiv_2211_08827.quadEnergy`, `Papers.arxiv_2211_08827.alphaCoeff`, `Papers.arxiv_2211_08827.betaCoeff`, `Papers.arxiv_2211_08827.logQuadEnergy`, `Papers.arxiv_2211_08827.delayedParam_eq_div_two_mul_k` | Exact recovery identity $\eta_j = (\dot{\xi}_j - \beta_j)/(2k)$ on $[d, \infty)$. |
| Section 3.2 filter realization & estimator | `Papers.arxiv_2211_08827.threeStageRegressor`, `Papers.arxiv_2211_08827.threeStageOutput`, `Papers.arxiv_2211_08827.omegaEst`, `Papers.arxiv_2211_08827.freqEstimator_exp_convergence`, `Papers.arxiv_2211_08827.freqEstimator_tendsto`, `Papers.arxiv_2211_08827.exists_freqEstimator_convergence_witness` | Tracks filter transient $\delta_j$ and corrects sign in $q_j$. |
| Section 3.3 filtered regression, DREM & $\hat{\eta}_i, \hat{\theta}_i$ | `Papers.arxiv_2211_08827.filteredStateOutput`, `Papers.arxiv_2211_08827.dremZ`, `Papers.arxiv_2211_08827.dremDelta`, `Papers.arxiv_2211_08827.etaEst`, `Papers.arxiv_2211_08827.thetaEst`, `Papers.arxiv_2211_08827.drem_paramObserver_exp_convergence`, `Papers.arxiv_2211_08827.freqAndParamObserver_exp_convergence`, `Papers.arxiv_2211_08827.exists_drem_paramObserver_witness` | Decouples subsystems via left multiplication by $Q_i$; uses causal $\hat{\theta}_i(t)$ evaluation. |
| Section 3.4 FCT-GPEBO (49)–(54) | `Papers.arxiv_2211_08827.hasDerivWithinAt_error_of_plant`, `Papers.arxiv_2211_08827.eq_fundMat_mulVec_of_error`, `Papers.arxiv_2211_08827.gpeboAdjugate_eq_det_smul_initialError`, `Papers.arxiv_2211_08827.fctGpebo_exact_recovery_of_integral_ge`, `Papers.arxiv_2211_08827.fctGpebo_finite_time_recovery_of_pe` | Proved under certainty equivalence ($\hat{\theta}_i = \theta_i$), causal initialization $t_0 \ge d$, and excitation on $\mathcal{P}^2$. |
| Section 4 simulation plant (lines 558–588) | `Papers.arxiv_2211_08827.simA`, `Papers.arxiv_2211_08827.simAOfInput`, `Papers.arxiv_2211_08827.simB`, `Papers.arxiv_2211_08827.simU`, `Papers.arxiv_2211_08827.simQ`, `Papers.arxiv_2211_08827.simOmega`, `Papers.arxiv_2211_08827.simTheta`, `Papers.arxiv_2211_08827.sim_existsUnique_plant_traj`, `Papers.arxiv_2211_08827.exists_fctGpebo_finiteTimeRecovery_witness` | Unique global trajectory (`u = simU`) and intended-domain FCT-GPEBO witness. |
