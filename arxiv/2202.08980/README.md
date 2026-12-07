# On the Strong Convergence of the Trajectories of a Tikhonov Regularized Second Order Dynamical System with Asymptotically Vanishing Damping (`arXiv:2202.08980v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

**Paper**: Szilárd Csaba László, *"On the strong convergence of the trajectories of a Tikhonov regularized second order dynamical system with asymptotically vanishing damping"*, `arXiv:2202.08980v1` (https://arxiv.org/abs/2202.08980; *Journal of Differential Equations*, 2023, DOI: https://doi.org/10.1016/j.jde.2023.03.014).

### 1. Local Absolute Continuity of $\dot{w}$ in Appendix B, Lemma 13

- **Source location**: `arXiv:2202.08980v1`, Appendix B, Lemma 13 (`strconv1.tex` lines 981–1018).
- **Observation**: Lemma 13 (adapted from H. Attouch and J. Peypouquet, *Mathematical Programming* 174, 2019, Lemma A.6) assumes only that $w : [t_0, +\infty[ \to \mathbb{R}$ ($t_0 > 0$) is continuously differentiable and bounded from below, and that
  $$p(t)\ddot{w}(t) + q(t)\dot{w}(t) \le k(t)$$
  holds for almost every $t > t_0$. In the proof (`strconv1.tex` lines 994–997), multiplying by the integrating factor $\frac{1}{p(t)}\exp\bigl(\int_{t_0}^t \frac{q(s)}{p(s)}\,ds\bigr)$ gives
  $$\frac{d}{dt}\left[\exp\left(\int_{t_0}^t \frac{q(s)}{p(s)}\,ds\right)\dot{w}(t)\right] \le \frac{1}{p(t)}\exp\left(\int_{t_0}^t \frac{q(s)}{p(s)}\,ds\right)k(t),$$
  which is then integrated over $[t_0, T]$ by the Fundamental Theorem of Calculus to obtain equation (59). Applying the Fundamental Theorem of Calculus to $t \mapsto \exp\bigl(\int_{t_0}^t \frac{q(s)}{p(s)}\,ds\bigr)\dot{w}(t)$ on $[t_0, T]$ requires $\dot{w}$ to be locally absolutely continuous on $[t_0, +\infty[$ (matching Lemma A.6 of Attouch and Peypouquet, 2019, and analogous to the local absolute continuity hypothesis stated explicitly in Lemma 11 on line 959). Without local absolute continuity of $\dot{w}$, a singular continuous component in $\dot{w}$ can increase across a Lebesgue-null set while keeping $\ddot{w}(t) + \dot{w}(t) = 0$ almost everywhere.
- **Counterexample (`Papers/arxiv_2202_08980/WellPosedness.lean`)**: `Papers.arxiv_2202_08980.damped_ineq_contDiff_one_counterexample`, verified under standard Lean axioms, constructs a globally $C^1$ nonnegative function $w : \mathbb{R} \to \mathbb{R}$ on $[1, +\infty[$ ($t_0 = 1$) from a Cantor–Lebesgue staircase ramp with constant coefficients $p(t) = 1$, $q(t) = 1$, and $k(t) = 0$ such that:
  1. $w \in C^1(\mathbb{R})$ and $w(t) \ge 0$ for all $t \ge 1$ (so $w$ is bounded from below on $[1, +\infty[$);
  2. $t \mapsto \exp\bigl(-\int_1^t \frac{1}{1}\,ds\bigr)$ and the associated forcing kernel (identically $0$) belong to $L^1(1, +\infty[$;
  3. $\dot{w}$ is differentiable almost everywhere on $(1, +\infty[$ and satisfies $1 \cdot \ddot{w}(t) + 1 \cdot \dot{w}(t) = 0 \le 0$ almost everywhere on $(1, +\infty[$;
  4. yet $\dot{w}(t) \ge \frac{1}{2e} > 0$ for all $t \ge 2$, so $[\dot{w}]_+ \notin L^1(1, +\infty[$ and $\lim_{t \to +\infty} w(t)$ does not exist in $\mathbb{R}$ (indeed $w(t) \to +\infty$).
- **Sharp formulations (`Papers/arxiv_2202_08980/WellPosedness.lean`)**: Verified under standard Lean axioms in:
  - `Papers.arxiv_2202_08980.integrableOn_posPart_and_exists_tendsto_of_contDiffOn_one` ($w \in C^1([t_0, +\infty[)$ bounded below with locally absolutely continuous right-ray derivative $\dot{w}$ on $[t_0, +\infty[$),
  - `Papers.arxiv_2202_08980.integrableOn_posPart_and_exists_tendsto_of_damped_ineq` (locally absolutely continuous $w$ and $\dot{w}$ on $[t_0, +\infty[$), and
  - `Papers.arxiv_2202_08980.integrableOn_posPart_and_exists_tendsto_of_contDiffOn_two` ($w \in C^2([t_0, +\infty[)$).
- **Impact on downstream results**: None of the main theorems of `arXiv:2202.08980v1` or Lemma 6 (`strconv1.tex` lines 498–554) are affected. Lemma 6 is the sole place in the paper that invokes Lemma 13, applying it to $w(t) = \frac{1}{2}\|x(t) - x^*\|^2$ along a classical $C^2([t_0, +\infty[, \mathcal{H})$ trajectory $x$, for which $w \in C^2([t_0, +\infty[)$ and $\dot{w}$ is continuously differentiable (hence locally absolutely continuous) on $[t_0, +\infty[$.

## Source & Attribution

- **Title**: *On the strong convergence of the trajectories of a Tikhonov regularized second order dynamical system with asymptotically vanishing damping*
- **Author(s)**: Szilárd Csaba László
- **Copyright**: Copyright © 2022 Szilárd Csaba László (for `arXiv:2202.08980v1`, retained under CC BY 4.0; published in *Journal of Differential Equations*, 2023).
- **Source**: https://arxiv.org/abs/2202.08980 (`arXiv:2202.08980v1`); *Journal of Differential Equations*, 2023, DOI: https://doi.org/10.1016/j.jde.2023.03.014
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint `arXiv:2202.08980v1`. No endorsement by or affiliation with the original author or copyright holders is implied.

## Mathematical Overview & Scope

This directory formalizes `arXiv:2202.08980v1` (`strconv1.tex`), studying the continuous-time Tikhonov-regularized inertial dynamical system with asymptotically vanishing damping on an arbitrary complete real Hilbert space $\mathcal{H}$:

$$\ddot{x}(t) + \frac{\alpha}{t^q}\dot{x}(t) + \nabla g(x(t)) + \frac{a}{t^p}x(t) = 0, \qquad x(t_0) = u_0,\quad \dot{x}(t_0) = v_0,$$

where $t_0 > 0$, $\alpha, q, a, p > 0$, and $g : \mathcal{H} \to \mathbb{R}$ is a convex $C^1$ functional with $\mathrm{argmin}\, g \neq \emptyset$ and $\nabla g$ Lipschitz continuous on bounded subsets.

All compiled definitions, intermediate Lyapunov identities, auxiliary lemmas, main theorems, and quantitative remarks in `arXiv:2202.08980v1` are verified in Lean 4 inside `namespace Papers.arxiv_2202_08980` (exported via `Papers/arxiv_2202_08980.lean`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or unproved hypotheses:

- **Global Cauchy well-posedness (Appendix A.1, Theorem 10)**: Global existence and uniqueness on $[t_0, \infty)$ of classical $C^2([t_0, \infty), \mathcal{H})$ trajectories via the phase-space Hamiltonian formulation and dissipation of $W(t) = \frac{1}{2}\|\dot{x}(t)\|^2 + g(x(t)) + \frac{a}{2t^p}\|x(t)\|^2$.
- **Pointwise convergence rates across $0 < q < 1, 0 < p \le 2$ and critical $q = 1$ (Section 2, Theorem 1 and Remark 3)**: $O(t^{-2q})$ and $O(t^{-q})$ rates for $0 < q < p/2 \le 1$ (including the critical line $p = q + 1$ and the boundary case $p = 2, a = q(1 - q)$), $O(t^{-p})$ and $O(t^{-p/2})$ rates for $p/2 \le q < 1$, and critical $q = 1, \alpha > 3$ rates for $0 < p \le 2$ and $p \ge 2$.
- **Integral dissipation and weak convergence for $q + 1 < p \le 2$ (Section 2, Theorem 4, Remark 5, Lemma 6, Theorem 7)**: Trajectory boundedness, $L^1([t_0, \infty))$ integrability of $t^q\|\dot{x}(t)\|^2$ and $t^q(g(x(t)) - \min g)$, anchor-distance limits $\lim_{t \to \infty}\|x(t) - x^*\|$ via incomplete-gamma subexponential kernel bounds and the damped second-order differential inequality lemma, refined $o(t^{-q})$ and $o(t^{-2q})$ rates, and weak convergence of $x(t)$ in `toWeakSpace ℝ H` to a unique global minimizer in $\mathrm{argmin}\, g$.
- **Strong convergence to the minimum-norm minimizer for $0 < q < 1, 0 < p < q + 1$ (Section 3, Theorem 8)**: Strong convergence $\lim_{t \to \infty}\|x(t) - x^*\| = 0$ toward $x^* = \mathrm{proj}_{\mathrm{argmin}\, g}(0)$ (`InnerProductSpace.minNormMinimizer`), tracking rates $\|x(t) - x_t\| = O(t^{-(q-p+1)})$ and $O(t^{-(1-q)/2})$ relative to the Tikhonov curve $x_t$, and velocity and objective-gap rates across $\frac{3q+1}{2} \le p \le \frac{4q+2}{3}$, $\frac{4q+2}{3} < p < q + 1$, and $0 < p < \frac{3q+1}{2}$.
- **Planar quadratic experiments and infinite-dimensional $\ell^2(\mathbb{N})$ benchmarks (Section 1 & Section 4)**: Optimal parameter specializations ($p = 2q$, $p = \frac{4q+2}{3}$, and fixed $p \in (0, 2)$ with $q \in (\max(0, \frac{2p-1}{3}), 1)$), all analytical properties and parameter-regime trajectories for Section 4's planar non-strongly-convex objective $g(x, y) = (m x + n y)^2$ on `EuclideanSpace ℝ (Fin 2)`, and an infinite-dimensional benchmark on `lp (fun _ : ℕ ↦ ℝ) 2` with infinite-dimensional minimizer set and nonzero minimum-norm minimizer. Empirical MATLAB `ode45` numerical plots in Section 4 (Figures 1–2) are outside theorem scope.
- **Formalization note (`## Formalization Notes`)**: In Appendix B, Lemma 13, applying the Fundamental Theorem of Calculus to $\exp\bigl(\int_{t_0}^t \frac{q(s)}{p(s)}\,ds\bigr)\dot{w}(t)$ requires $\dot{w}$ to be locally absolutely continuous on $[t_0, \infty)$ (proved alongside a $C^1$ Cantor-staircase counterexample in `WellPosedness.lean`); Lemma 6 and all main theorems are unaffected because $w(t) = \frac{1}{2}\|x(t) - x^*\|^2$ is $C^2$.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2202_08980/Defs.lean` | `argminSet`, `minVal`, `tikhonovObj`, convexity/gradient identities, and `IsTikhonovDynSysSolution` (Eq. (1)). |
| `Papers/arxiv_2202_08980/CauchyEnergy.lean` | `cauchyEnergy`, energy dissipation identity, `hamiltonianField` (Eq. (57)), and global uniqueness `eqOn_of_isTikhonovDynSysSolution`. |
| `Papers/arxiv_2202_08980/WellPosedness.lean` | Global existence and uniqueness (`exists_unique_isTikhonovDynSysSolution`, `tikhonovTrajectory`, Theorem 10) and Appendix B lemmas (Lemmas 11, 12, and 13). |
| `Papers/arxiv_2202_08980/LyapunovEnergy.lean` | Section 2 Lyapunov functional `lyapunovEnergy` (Eq. (2)) and differential inequalities (Eqs. (6)–(10)). |
| `Papers/arxiv_2202_08980/PointwiseEstimates.lean` | Power-law Gronwall lemmas, Theorem 1, and Remark 3. |
| `Papers/arxiv_2202_08980/IntegralEstimates.lean` | Dissipation inequality (Eq. (17)), Theorem 4, and Remark 5 ($q = 1, p > 2$ with $\alpha > 3$ and $\alpha = 3$). |
| `Papers/arxiv_2202_08980/WeakConvergence.lean` | Anchor-distance convergence Lemma 6, weak convergence and $o$-estimates Theorem 7, and Section 1 Item 2 summary. |
| `Papers/arxiv_2202_08980/TikhonovLyapunov.lean` | Tikhonov curve `tikhonovApprox` (Eqs. (31)–(36)), `strongLyapunovEnergy` (Eq. (37)), local absolute continuity, and the Gronwall inequality (Eq. (47)). |
| `Papers/arxiv_2202_08980/StrongConvergence.lean` | Strong convergence to `InnerProductSpace.minNormMinimizer`, tracking rates, and decay rates (Theorem 8 and Section 1 Item 1). |
| `Papers/arxiv_2202_08980/Examples.lean` | Section 1 parameter specializations, Section 4 planar quadratic `planarQuadraticObj` and experiment regimes, and infinite-dimensional $\ell^2(\mathbb{N})$ benchmarks. |

Reusable general prerequisites (Hilbert-space Rademacher differentiability and Bochner FTC for Lipschitz curves, continuous-time Opial weak convergence, convex Tikhonov regularization and Attouch–Cominetti strong convergence, and damped second-order differential inequality limits) live in `PaperLib.Optimization.FirstOrder.{LipschitzCurve,ContinuousOpial,TikhonovReg,TikhonovCurve}` and `PaperLib.Analysis.ODE.{QuasiFejer,DampedSecondOrder}`.
