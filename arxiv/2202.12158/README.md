# Tube Stochastic Optimal Control for Nonlinear Constrained Trajectory Optimization Problems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Naoya Ozaki, Stefano Campagnola, and Ryu Funase, *Tube Stochastic Optimal
Control for Nonlinear Constrained Trajectory Optimization Problems* (`arXiv:2202.12158v1`,
*Journal of Guidance, Control, and Dynamics*, Vol. 43, No. 4, April 2020, pp. 645–655,
DOI `10.2514/1.G004363`).

## Formalization Notes

The notes below record mathematical and typographical discrepancies identified in the compiled LaTeX
source of `arXiv:2202.12158v1` (*Tube Stochastic Optimal Control for Nonlinear Constrained
Trajectory Optimization Problems*, by Naoya Ozaki, Stefano Campagnola, and Ryu Funase), together
with their formalized counterexamples and repairs in `namespace Papers.arxiv_2202_12158`.

### 1. Section 3.4, Eq. (22): State Covariance Centered at Stage-`k` Mean

- **Source location**: `contents/3_tsoc_by_ut.tex`, line 130 (Section 3.4, *Deterministic Expression
  of the Dynamical System*, Eq. (22)).
- **Printed statement**:
  $$\bm{\mathrm{P}}_{k+1} = \mathbb{E}\left[ \left\{ \bm{f}_k(\bm{x}_k, \bm{u}_k, \bm{w}_k) - \bar{\bm{x}}_{k} \right\} \left\{ \bm{f}_k(\bm{x}_k, \bm{u}_k, \bm{w}_k) - \bar{\bm{x}}_{k} \right\}^T \right]$$
  which subtracts the stage-$k$ mean $\bar{\bm{x}}_k$ instead of the stage-$k+1$ mean
  $\bar{\bm{x}}_{k+1}$ (whereas the unscented-transform expression in Eq. (23), line 131, correctly
  subtracts $\bar{\bm{x}}_{k+1}$).
- **Counterexample & formalization**: In `Papers/arxiv_2202_12158/TubeDynamics.lean`,
  `tsocNextCovCenteredAt_eq_add_vecMulVec` proves the parallel-axis identity showing that centering
  around $\bar{\bm{x}}_k$ instead of $\bar{\bm{x}}_{k+1}$ adds the rank-one outer product
  $(\bar{\bm{x}}_{k+1} - \bar{\bm{x}}_k)(\bar{\bm{x}}_{k+1} - \bar{\bm{x}}_k)^T$. Theorems
  `tsocNextCovCenteredAt_ne_tsocNextCov_of_mean_ne`,
  `doubleInteg_cov_center_mismatch_counterexample`, and
  `doubleInteg_gaussian_cov_center_mismatch` prove that on the Section 4 Table 1 double integrator
  benchmark at stage $0$ with unit thrust $u_0 = 1$, centering around $\bar{\bm{x}}_0$ inflates the
  $(1, 1)$ velocity variance entry by $(1/4)^2 = 1/16$.
- **Formalization**: Center the propagated covariance at the stage-$k+1$ mean $\bar{\bm{x}}_{k+1}$ as
  implemented in `tsocNextCov` (matching Eq. (23)).

### 2. Section 3.5, First Line of $\mathbb{V}[c]$ (Leading to Eq. (33)): Asymmetric Subtraction of $u_{UB}^2$ Inside Variance Square

- **Source location**: `contents/3_tsoc_by_ut.tex`, line 185 (Section 3.5, *Deterministic
  Expression of Control Constraints*, unnumbered first line of $\mathbb{V}[c(\bm{\mu}_k(\bm{x}_k))]$
  leading to Eq. (33) on line 186; Eq. (32) on line 184 is $\mathbb{E}[c(\bm{\mu}_k(\bm{x}_k))]$).
- **Printed statement**:
  $$\mathbb{V}\left[c(\bm{\mu}_k(\bm{x}_k))\right] \simeq \sum_{i=0}^{2n_x} c_x^{(i)} \left\{\left\|\bm{\mu}_k(\bm{\mathcal{X}}_k^{(i)})\right\|^2 - u_{UB}^2 - \mathbb{E}\left[\left\|\bm{\mu}_k(\bm{x}_k)\right\|^2\right]\right\}^2$$
  where $-u_{UB}^2$ is retained in $c(\bm{\mu}_k(\bm{\mathcal{X}}_k^{(i)})) = \|\bm{\mu}_k(\bm{\mathcal{X}}_k^{(i)})\|^2 - u_{UB}^2$
  while omitted from the subtracted expectation
  $\mathbb{E}[c(\bm{\mu}_k(\bm{x}_k))] = \mathbb{E}[\|\bm{\mu}_k(\bm{x}_k)\|^2] - u_{UB}^2$ (whereas
  Eq. (33), line 186, cancels $-u_{UB}^2$ from both terms).
- **Counterexample & formalization**: In `Papers/arxiv_2202_12158/TubeConstraints.lean`,
  `tsocControlNormSqVarLiteral_eq` proves that whenever the unscented-transform weights sum to $1$,
  the literal line-185 expression equals $\mathbb{V}[\|\bm{u}_k\|^2] + u_{UB}^4$. Theorems
  `tsocControlNormSqVarLiteral_ne` and `tsocControlNormSqVarLiteral_earthMars_ne` prove strict
  inequality for every $u_{UB} \ne 0$, including the Section 5 Earth–Mars benchmark parameters
  ($u_{UB} = 10^{-6}$, excess $u_{UB}^4 = 10^{-24}$).
- **Formalization**: Cancel $-u_{UB}^2$ symmetrically in both terms as written in Eq. (33) and
  formalized in `tsocControlNormSqVar`.

### 3. Appendix A, Eq. (A4): Missing Parentheses in Central Sigma-Point Weight

- **Source location**: `contents/9_appendix.tex`, line 27 (Appendix A, *Unscented Transform*,
  Eq. (A4); see also Eq. (A5) on line 28).
- **Printed statement**:
  $$c^{(0)} = \kappa/n+\kappa, \qquad c^{(j)} = 1/2(n+\kappa), \ \ j \in \mathbb{N}_{1:2n}$$
  Without parentheses around $n + \kappa$, the literal expression $\kappa/n + \kappa$ differs from
  $\frac{\kappa}{n + \kappa}$ (which is written with an explicit fraction bar in Section 3.2,
  Eqs. (8) and (10)).
- **Counterexample & formalization**: In `Papers/arxiv_2202_12158/UnscentedTransform.lean`,
  `one_lt_sum_utWeightLiteralA4` and `sum_utWeightLiteralA4_ne_one` prove that for every $n > 0$ and
  $\kappa > 0$, the literal weights with $c^{(0)} = \kappa/n + \kappa$ sum to strictly more than $1$,
  violating normalization of the unscented-transform weights.
- **Formalization**: Define $c^{(0)} = \frac{\kappa}{n + \kappa}$ and $c^{(j)} = \frac{1}{2(n + \kappa)}$
  as formalized in `utWeight`, for which `sum_utWeight` proves $\sum_{i=0}^{2n} c^{(i)} = 1$
  whenever $n + \kappa \ne 0$.

## Source & Attribution

- **Title**: *Tube Stochastic Optimal Control for Nonlinear Constrained Trajectory Optimization Problems*
- **Author(s)**: Naoya Ozaki, Stefano Campagnola, Ryu Funase
- **Copyright**: Copyright © 2022 Naoya Ozaki, Stefano Campagnola, Ryu Funase (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.12158 (`arXiv:2202.12158v1`); DOI: https://doi.org/10.2514/1.G004363; Journal of Guidance Control and Dynamics, Vol.43, No.4, April 2020, pp. 645-655
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

All declarations live inside `namespace Papers.arxiv_2202_12158` and are exported by
`Papers/arxiv_2202_12158.lean`:

| Module | Source Sections | Summary |
|:--- |:--- |:--- |
| `Papers/arxiv_2202_12158.lean` | All | Top-level entry module re-exporting all formalization components. |
| `Papers/arxiv_2202_12158/UnscentedTransform.lean` | Appendix A, Sec. 3.2 | Sigma-point weights, symmetric matrix square root via `CFC.sqrt`, single-variable and independent product-space UT mean/covariance estimators, affine and quadratic exactness, pushforward bridge to `TauCeti.Probability.multivariateGaussian`, and Eq. (A4) parentheses counterexample. |
| `Papers/arxiv_2202_12158/StochasticControl.lean` | Sec. 2, Sec. 3.3, Sec. 3.5, Appendix B | Discrete-time closed-loop stochastic state rollout, Markov control policies, finite-horizon objective expectation linearity, scalar chance constraints, Gaussian $3\sigma$ equivalence ($\Phi(3) > 0.997$), Cantelli one-sided bound ($9/10$), and smoothed variance regularization. |
| `Papers/arxiv_2202_12158/TubeTranscription.lean` | Sec. 3.2 | State, control, and uncertainty sigma-point ensembles, pairwise sigma-point distinctness under positive-definite covariance, and exact global $C^\infty$ and piecewise-linear interpolating feedback policies. |
| `Papers/arxiv_2202_12158/TubeObjective.lean` | Sec. 3.3 | Deterministic unscented-transform transcription of stage, terminal, and finite-horizon objectives (`J_D`), plus quadratic terminal covariance trace identities. |
| `Papers/arxiv_2202_12158/TubeDynamics.lean` | Sec. 3.4 | Deterministic unscented-transform dynamics propagation and Gaussian resampling (`F_k`), multi-step exact affine tube propagation, and Section 3.4 Eq. (22) covariance-centering analysis. |
| `Papers/arxiv_2202_12158/TubeConstraints.lean` | Sec. 3.5 | Deterministic $3\sigma$ control norm-squared constraints (`C_k`), smoothed variance regularization, Gaussian and Cantelli chance-constraint bridges, and Section 3.5 Eq. (33) (first line) analysis. |
| `Papers/arxiv_2202_12158/TubeOptimalControl.lean` | Sec. 3.6, Sec. 4, Sec. 5 | Full deterministic TSOC problem (`IsTSOCFeasible`, `IsTSOCOptimal`), optimal value uniqueness, and intended-domain feasibility witnesses on both benchmarks. |
| `Papers/arxiv_2202_12158/DDP.lean` | Sec. 1, Sec. 2 | Finite-horizon discrete-time Bellman value function, verification, dynamic programming optimality, and value-function uniqueness. |
| `Papers/arxiv_2202_12158/DDPBackwardPass.lean` | Sec. 3.7 | Second-order Bellman Q-expansion, Newton/Riccati backward pass, completion of squares, Schur-complement PSD preservation, line-search forward sweep, and algebraic LQR/Riccati bridge. |
| `Papers/arxiv_2202_12158/DDPBenchmarks.lean` | Sec. 3.7, Sec. 4, Sec. 5 | DDP/Riccati and Bellman value bounds on the Double Integrator and Low-Thrust Earth–Mars benchmarks, including positive definiteness of the mass-leak regularized stage Hessian. |
| `Papers/arxiv_2202_12158/DoubleIntegrator.lean` | Sec. 4 | Discrete-time 1D double integrator dynamics, closed-form position/velocity rollouts, Kalman controllability, Table 1 $81\%$ duty-cycle bounds, minimum-fuel lower bound, and explicit feasible bang-coast-bang trajectory. |
| `Papers/arxiv_2202_12158/LowThrust.lean` | Sec. 5 | Planar two-body low-thrust equations of motion, specific orbital energy and angular momentum conservation/variation laws, prograde thrust optimality, RK4 discretization, mass-leak cost regularity, and $(L_{\mathrm{sf}}, T_{\mathrm{sf}})$ non-dimensional scaling invariance. |

## Verification & Scope

- Every theorem and lemma is proved unconditionally under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.
- The empirical Monte Carlo sample plots and numerical solver convergence figures in Sections 4.2–4.3
  and 5.2 represent computational simulation experiments rather than formal theorem claims; all
  underlying mathematical formulations, dynamical systems, cost functionals, duty-cycle and scaling
  properties, and concrete feasible trajectories for both benchmarks are formally verified.
- Three typographical/algebraic discrepancies in `arXiv:2202.12158v1` are documented with
  formalized counterexamples and repairs in `## Formalization Notes`.
