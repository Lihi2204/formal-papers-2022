# Strategic Multi-Task Coordination Over Regular Networks of Robots With Limited Computation and Communication Capabilities

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

* **Authors**: Yi Wei and Marcos M. Vasconcelos
* **Source**: [`arXiv:2212.10968v1`](https://arxiv.org/abs/2212.10968)

## Formalization Notes

The notes below record minor mathematical typographical and sign-convention discrepancies identified
in the compiled LaTeX source of `arXiv:2212.10968v1` (*"Strategic multi-task coordination over
regular networks of robots with limited computation and communication capabilities"*, Yi Wei and
Marcos M. Vasconcelos), together with their formalized Lean 4 counterexamples and repaired
statements in `namespace Papers.arxiv_2212_10968`.

---

### 1. Proposition 1 (Section II-A, `MTGG.tex` lines 223–230): $\min$ vs. $\max$ Degree Threshold $L_{ij}$

* **Source location**: `arXiv:2212.10968v1`, Section II-A, Proposition 1 (`MTGG.tex`, lines
  223–230, Equations (5)–(7)) and Figure 2 (`MTGG.tex`, lines 208–217).
* **Source statement**: For two connected agents $i, j \in [N]$ in the bimatrix game of Figure 2,
  Proposition 1 defines
  $$L_{ij} \overset{\mathrm{def}}{=} \frac{N}{\min\{|\mathcal{N}_i|,\, |\mathcal{N}_j|\}}$$
  and states that the pure-strategy Nash equilibrium set $\mathcal{S}_{ij}$ is given by:
  * Equation (5): $\mathcal{S}_{ij} = \{(1, 1)\}$ for $\theta_1 - \theta_2 < -L_{ij}$,
  * Equation (6): $\mathcal{S}_{ij} = \{(1, 1), (2, 2)\}$ for $-L_{ij} \le \theta_1 - \theta_2 \le L_{ij}$,
  * Equation (7): $\mathcal{S}_{ij} = \{(2, 2)\}$ for $\theta_1 - \theta_2 > L_{ij}$.
* **Note**: In the bimatrix game of Figure 2 (`MTGG.tex`, lines 210–214),
  player $i$ receives payoff $\frac{1}{|\mathcal{N}_i|} - \frac{\theta_t}{N}$ when both players
  coordinate on task $t \in \{1, 2\}$ and $-\frac{\theta_t}{N}$ when they miscoordinate, while
  player $j$ receives $\frac{1}{|\mathcal{N}_j|} - \frac{\theta_t}{N}$ on coordination and
  $-\frac{\theta_t}{N}$ on miscoordination. Therefore:
  * $(1, 1)$ is a pure-strategy Nash equilibrium if and only if
    $\frac{1}{|\mathcal{N}_i|} - \frac{\theta_1}{N} \ge -\frac{\theta_2}{N}$ and
    $\frac{1}{|\mathcal{N}_j|} - \frac{\theta_1}{N} \ge -\frac{\theta_2}{N}$, i.e.,
    $$\theta_1 - \theta_2 \le \min\left\{\frac{N}{|\mathcal{N}_i|},\, \frac{N}{|\mathcal{N}_j|}\right\} = \frac{N}{\max\{|\mathcal{N}_i|,\, |\mathcal{N}_j|\}}.$$
  * Symmetrically, $(2, 2)$ is a pure-strategy Nash equilibrium if and only if
    $$\theta_1 - \theta_2 \ge -\frac{N}{\max\{|\mathcal{N}_i|,\, |\mathcal{N}_j|\}}.$$
  Thus the three-regime threshold is $\frac{N}{\max\{|\mathcal{N}_i|, |\mathcal{N}_j|\}}$ rather
  than $\frac{N}{\min\{|\mathcal{N}_i|, |\mathcal{N}_j|\}}$. When $|\mathcal{N}_i| = |\mathcal{N}_j|$
  (in particular on any $K$-regular graph, the primary setting of the paper),
  $\min\{|\mathcal{N}_i|, |\mathcal{N}_j|\} = \max\{|\mathcal{N}_i|, |\mathcal{N}_j|\}$ and the two
  thresholds coincide.
* **Formalized counterexample and amended statements** ([`BimatrixGame.lean`](Papers/arxiv_2212_10968/BimatrixGame.lean)):
  * `exists_connected_bimatrixNashSet_ne_of_bimatrixThresholdMin`: Constructs the 3-vertex connected
    path graph `pathGraph3` ($0$–$1$–$2$, $N = 3$) on edge $(0, 1)$ with $|\mathcal{N}_0| = 1$ and
    $|\mathcal{N}_1| = 2$ (so `bimatrixThresholdMin pathGraph3 0 1 = 3` and
    `bimatrixThreshold pathGraph3 0 1 = 3 / 2`) and task difficulties $\theta = ![2, 0]$. Although
    $-3 \le \theta_1 - \theta_2 = 2 \le 3$ lies inside $[-L_{01}, L_{01}]$,
    `bimatrixNashSet pathGraph3 ![2, 0] 0 1 = {(task2, task2)} ≠ {(task1, task1), (task2, task2)}`.
  * `bimatrixNashSet_eq_singleton_task1_of_lt`, `bimatrixNashSet_eq_pair_of_mem_Icc`,
    `bimatrixNashSet_eq_singleton_task2_of_gt`, `bimatrixNashSet_regular_regimes`: Proves the sharp
    three-regime classification with `bimatrixThreshold` for arbitrary degrees, as well as with
    `bimatrixThresholdMin` whenever $|\mathcal{N}_i| = |\mathcal{N}_j|$ (and on every connected
    $K$-regular graph with $1 < N$).

---

### 2. Equation (8) (Section II-A, `MTGG.tex` lines 242–245): Neighborhood Normalization $1/|\mathcal{N}_j|$ vs. $1/|\mathcal{N}_i|$

* **Source location**: `arXiv:2212.10968v1`, Section II-A, Equation (8) (`MTGG.tex`, lines
  242–245).
* **Source statement**: Equation (8) writes the pairwise utility function of agent $i$ when
  interacting with neighbor $j \in \mathcal{N}_i$ as
  $$\mathcal{U}_i(a_i, a_j, \theta) \overset{\mathrm{def}}{=} \mathbf{1}(a_i = 1)\left(\frac{1}{|\mathcal{N}_i|}\mathbf{1}(a_j = 1) - \frac{\theta_1}{N}\right) + \mathbf{1}(a_i = 2)\left(\frac{1}{|\mathcal{N}_j|}\mathbf{1}(a_j = 2) - \frac{\theta_2}{N}\right).$$
* **Note**: In the bimatrix payoff table of Figure 2 (`MTGG.tex`, lines 210–214)
  and in the conditional expected utility expansion in Section IV, Equation (15) (`MTGG.tex`, lines
  339–341), agent $i$'s coordination bonus is normalized by agent $i$'s own neighborhood size
  $\frac{1}{|\mathcal{N}_i|}$ in both the $a_i = 1$ and $a_i = 2$ branches. In Equation (8), the
  subscript $j$ in $\frac{1}{|\mathcal{N}_j|}$ in the $a_i = 2$ branch is a typographical slip for
  $i$ ($\frac{1}{|\mathcal{N}_i|}$); on any $K$-regular graph ($|\mathcal{N}_i| = |\mathcal{N}_j| = K$),
  the two expressions are identical.
* **Formalized comparison and repair** ([`Defs.lean`](Papers/arxiv_2212_10968/Defs.lean), [`BimatrixGame.lean`](Papers/arxiv_2212_10968/BimatrixGame.lean)):
  * `pairwiseUtility` models the player-indexed normalization $\frac{1}{|\mathcal{N}_i|}$ in both
    branches (matching Figure 2 and Section IV, Equation (15)), while `printedPairwiseUtility`
    models the literal Equation (8) expression with $\frac{1}{|\mathcal{N}_j|}$ in the second
    branch.
  * `exists_connected_printedPairwiseUtility_ne` witnesses separation on `pathGraph3` at edge
    $(0, 1)$, while `printedPairwiseUtility_eq_pairwiseUtility` and
    `printedPairwiseUtility_eq_pairwiseUtility_of_isRegularOfDegree` prove agreement whenever
    $|\mathcal{N}_i| = |\mathcal{N}_j|$ (and on every $K$-regular graph).

---

### 3. Equation (32) and Boundary Strictness (Section V, `MTGG.tex` lines 463–465, 504): Sign and Diagonal Value of $\mathcal{F}(y)$

* **Source location**: `arXiv:2212.10968v1`, Section V, Proof of Theorem 1, Equation (32)
  (, `MTGG.tex`, lines 463–465) and concluding sentence (`MTGG.tex`, line 504).
* **Source statement**: In the proof of Theorem 1, taking the diffuse limit $d_1, d_2 \to 1$ and
  $\sigma_W^2 \to 1$ with $\lambda = [+1, -1]^{\mathsf{T}}$ and $\tau = 0$ in the homogeneous
  regular-graph best-response inequality (Section IV-C, Equation (27), `MTGG.tex`, lines 420–422)
  compares $\mathbf{E}\big[\Phi\big(\frac{y_2 - y_1}{\sqrt{\alpha_1^2 + \alpha_2^2}} - W\big)\big]$
  against $\frac{1}{2} + \frac{\rho}{2}(y_1 - y_2)$. Equation (32) then defines
  $$\mathcal{F}(y) \overset{\mathrm{def}}{=} \mathbf{E}\left[\Phi\left(\frac{y_2 - y_1}{\sqrt{\alpha_1^2 + \alpha_2^2}} - W\right)\right] - \frac{1}{2} - \frac{\rho}{2}(y_2 - y_1),$$
  printing $-\frac{\rho}{2}(y_2 - y_1)$ instead of $-\frac{\rho}{2}(y_1 - y_2) = +\frac{\rho}{2}(y_2 - y_1)$.
  At the end of the proof (`MTGG.tex`, line 504), the text writes "$\mathcal{F}(y) < 0$ for all
  points in $\{y \in \mathbb{R}^2 \mid y_1 \ge y_2\}$".
* **Note**:
  1. Equation (35) (`MTGG.tex`, lines 481–483) computes the gradient $\nabla \mathcal{F}(y) = \delta(y)[-1, +1]^{\mathsf{T}}$ with $+\frac{\rho}{2}$ inside $\delta(y)$, which matches the linear term $-\frac{\rho}{2}(y_1 - y_2) = +\frac{\rho}{2}(y_2 - y_1)$ from Equation (27) (whereas the literal $-\frac{\rho}{2}(y_2 - y_1)$ in Equation (32) becomes negative for large $y_2 - y_1 > 0$).
  2. Along the diagonal $\mathcal{L} = \{y \in \mathbb{R}^2 \mid y_1 = y_2\}$, Equation (34) establishes
     $\mathcal{F}(y) = 0$; strict negativity $\mathcal{F}(y) < 0$ holds on $\{y \in \mathbb{R}^2 \mid y_1 > y_2\}$,
     while $\mathcal{F}(y) \le 0$ holds on $\{y \in \mathbb{R}^2 \mid y_1 \ge y_2\}$ (so $\mathrm{BR}_i(y) = 2 \iff y_1 > y_2$ as in Equation (14)).
* **Formalized counterexample and amended statements** ([`DiffuseEquilibrium.lean`](Papers/arxiv_2212_10968/DiffuseEquilibrium.lean)):
  * `printedDiffuseMargin` defines the literal Equation (32) expression with
    $-\frac{\rho}{2}(y_2 - y_1)$, and `printedDiffuseMargin_neg_of_pos_density` proves that for any
    $\rho > 0$, at $y = ![0, 2/\rho]$ we have $y_1 = 0 < 2/\rho = y_2$ yet
    `printedDiffuseMargin α ρ ![0, 2 / ρ] < 0`.
  * `diffuseMargin` defines $\mathcal{F}(y)$ with $-\frac{\rho}{2}(y_1 - y_2)$ matching Equations
    (27) and (35); `diffuseMargin_eq_zero_of_mem_diagonalObsSet`, `diffuseMargin_neg_iff`
    ($\mathcal{F}(y) < 0 \iff y_2 < y_1$), `diffuseMargin_nonpos_iff`, `diffuseBestResponse_eq_minStrategy`,
    `isDiffuseBayesianNashEquilibrium_minProfile`, and `isEpsBayesianNashEquilibrium_minProfile_tendsto_zero`
    complete Theorem 1 cleanly.

---

### 4. Equation (51) (Section VI, `MTGG.tex` lines 594–596): Partial Derivative Variable $\partial \xi$ vs. $\partial y$

* **Source location**: `arXiv:2212.10968v1`, Section VI, Proof of Theorem 2, Equation (51)
  (`MTGG.tex`, lines 594–596).
* **Source statement**: In the proof of Theorem 2, Equation (50) (`MTGG.tex`, lines 590–592) applies
  implicit differentiation to write
  $$\frac{dg(y)}{dy} = -\frac{\frac{\partial}{\partial y}\mathcal{G}(\xi, y)}{\frac{\partial}{\partial \xi}\mathcal{G}(\xi, y)}.$$
  Immediately below, Equation (51) (`MTGG.tex`, lines 594–596) states that when $a_1 > 0$ and
  $a_2 < 0$,
  $$\frac{\partial}{\partial \xi}\mathcal{G}(\xi, y) < 0 \quad \text{and} \quad \frac{\partial}{\partial \xi}\mathcal{G}(\xi, y) > 0,$$
  repeating $\partial \xi$ in the second inequality instead of $\partial y$.
* **Note**: A real number cannot simultaneously satisfy $< 0$ and $> 0$; the
  second inequality in Equation (51) refers to the partial derivative with respect to the second
  argument $y$ (i.e., $y_2^{(i)}$), namely $\frac{\partial}{\partial y}\mathcal{G}(\xi, y) > 0$,
  which corresponds to the numerator of Equation (50) when $a_2 < 0$.
* **Formalized repair** ([`SwitchingCurve.lean`](Papers/arxiv_2212_10968/SwitchingCurve.lean)):
  * `GaussianGameParams.partialDeriv_xi_switchingFunG_neg` proves
    $\frac{\partial}{\partial \xi}\mathcal{G}(\xi, y_2) < 0$ when $a_1 > 0$ and $\rho > 0$.
  * `GaussianGameParams.partialDeriv_y2_switchingFunG_pos` proves
    $\frac{\partial}{\partial y_2}\mathcal{G}(\xi, y_2) > 0$ when $a_1 > 0$, $a_2 < 0$, and
    $\rho > 0$.
  * `GaussianGameParams.deriv_switchingCurve_pos` combines both via Equation (50)
    (`GaussianGameParams.hasDerivAt_switchingCurve`) to conclude $g'(y_2) > 0$.

---

### 5. Equations (52)–(53) and Algorithm 1 (Section VI-A, `MTGG.tex` lines 615–647): Slope Sign in Affine Projection

* **Source location**: `arXiv:2212.10968v1`, Section VI-A, Equations (52)–(53) (`MTGG.tex`,
  lines 615–624) and Algorithm 1 (`MTGG.tex`, lines 629–647), compared with Definition 2
  (`MTGG.tex`, lines 285–293) and Table 1 (`MTGG.tex`, lines 653–673).
* **Source statement**: In Definition 2, an affine coordination strategy with $a_1 = 1$ selects Task 1
  when $y_1 + a_2 y_2 \le \tau$, i.e., $y_1 \le (-a_2) y_2 + \tau$, and Algorithm 1 initializes
  $a_2 < 0$ (`MTGG.tex`, line 638). Under $a_1 > 0$ and $a_2 < 0$, Theorem 2 shows that the
  best-response switching curve $g(y_2)$ (where $\mathrm{BR}_i(y) = 1 \iff y_1 \le g(y_2)$) is
  strictly increasing ($g'(y_2) > 0$). Equations (52)–(53) then define the affine projections
  $$\mathcal{P}(g) \overset{\mathrm{def}}{=} \arg\min_{a_2, \tau} \mathbf{E}\big[(a_2 Y_2 + \tau - g(Y_2))^2\big], \qquad \hat{\mathcal{P}}(g) \overset{\mathrm{def}}{=} \arg\min_{a_2, \tau} \frac{1}{M}\sum_{m=1}^M \big(a_2 y_2(m) + \tau - g(y_2(m))\big)^2,$$
  and Algorithm 1 line 4 sets $(a_2, \tau) \gets \hat{\mathcal{P}}(g)$.
* **Note**: Because $g$ is strictly increasing, the least-squares linear fit
  $y_2 \mapsto \hat{a}_2 y_2 + \hat{\tau}$ to $g(y_2)$ has strictly positive slope $\hat{a}_2 > 0$
  both in population (`populationAffineProj`) and empirically on any non-constant sample `y₂`
  (`empiricalAffineProj`), so setting $(a_2, \tau) \gets \hat{\mathcal{P}}(g)$ without negation
  violates Algorithm 1's initialization invariant $a_2 < 0$ in a single step and inverts the affine
  strategy boundary $y_1 + a_2 y_2 \le \tau$ (matching $y_1 \le -\hat{a}_2 y_2 + \tau \approx -g(y_2) + 2\hat{\tau}$).
  Parameterizing $y_1 \le (-a_2') y_2 + \tau'$ against $g(y_2)$ corresponds to minimizing
  $\big((-a_2') y_2 + \tau' - g(y_2)\big)^2$, which sets $(a_2', \tau') = (-\hat{a}_2, \hat{\tau})$
  with $a_2' < 0$, agreeing with the negative converged values $a_2^\star \approx -1.2 < 0$ reported
  in Table 1 (`MTGG.tex`, lines 661–669).
* **Formalized counterexample and amended statements** ([`AsymptoticsAndProjection.lean`](Papers/arxiv_2212_10968/AsymptoticsAndProjection.lean)):
  * `populationAffineProj_fst_pos_of_strictMono` and `populationAffineProj_switchingCurve_fst_pos`
    prove $0 < (\mathcal{P}(g)).1$ for strictly increasing $g$.
  * `empiricalAffineProj_fst_pos_of_strictMono` and `empiricalAffineProj_switchingCurve_fst_pos` prove
    $0 < (\hat{\mathcal{P}}(g)).1$ whenever $0 < \mathrm{Var}_M(y_2)$ and $g$ is strictly increasing.
  * `printedAlgorithm1Step` models the literal Equation (53) update and
    `printedAlgorithm1Step_sign_counterexample` constructs an explicit counterexample on Example 1
    (`y₂ = ![0, 1]`, starting from $p = (-2, 0)$ with $-2 < 0$) where `printedAlgorithm1Step`
    produces a strictly positive slope in one step.
  * `algorithm1Step` and `algorithm1Iter` negate the OLS slope (`(-fit.1, fit.2)`), with
    `algorithm1Step_invariant`, `algorithm1Iter_invariant`, and
    `empiricalProjError_neg_algorithm1Step_le` proving $a_2 < 0$ invariance for all $k \in \mathbb{N}$
    and empirical squared-error optimality for $y_1 + a_2' y_2 \le \tau'$.

## Source & Attribution

- **Title**: *Strategic multi-task coordination over regular networks of robots with limited computation and communication capabilities*
- **Author(s)**: Yi Wei, Marcos M. Vasconcelos
- **Copyright**: Copyright © 2022 Yi Wei, Marcos M. Vasconcelos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.10968 (`arXiv:2212.10968v1`); arXiv eess.SY (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Scope

This directory contains a complete Lean 4 formalization of the mathematical definitions, lemmas,
propositions, theorems, Example 1 benchmark, and affine projection operators in `arXiv:2212.10968v1`,
proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no external
axioms or conditional conjecture hypotheses.

The paper studies a multi-task coordination game over a connected undirected influence graph
$\mathcal{G} = ([N], \mathcal{E})$ of $N > 1$ robotic agents choosing between two tasks
$t \in \{1, 2\}$ of unknown difficulties $\Theta = (\Theta_1, \Theta_2)$ drawn from independent
centered Gaussian priors $\Theta_t \sim \mathcal{N}(0, \sigma_t^2)$. Each agent $i \in [N]$ observes
a noisy measurement $Y^{(i)} = \Theta + Z^{(i)}$ with independent Gaussian observation noise
$Z_t^{(i)} \sim \mathcal{N}(0, \alpha_t^2)$ and selects a measurable task-allocation policy
$\gamma_i : \mathbb{R}^2 \to \{1, 2\}$ to maximize its expected coordination utility
$\mathcal{J}_i(\gamma_i, \Gamma_{-i}) = \mathbf{E}[\mathcal{V}_i(A_i, A_{-i}, \Theta)]$ over its
neighborhood $\mathcal{N}_i$ in $\mathcal{G}$.

Five minor mathematical typographical discrepancies identified during formalization (Proposition 1's
$\min$ vs. $\max$ degree threshold $L_{ij}$, Equation (8)'s $1/|\mathcal{N}_j|$ vs. $1/|\mathcal{N}_i|$
normalization, Equation (32)'s linear term sign and line 504's strictness at $y_1 = y_2$ in
$\mathcal{F}(y)$, Equation (51)'s repeated $\partial\xi$ vs. $\partial y$, and Equations (52)–(53)
/ Algorithm 1's affine slope sign convention) are documented with formalized comparisons and repairs
in `## Formalization Notes`. Section VII and Table 1 (`MTGG.tex` lines 649–673) as well as Figures 3
and 4 present numerical experiments rather than mathematical theorems; the structural Algorithm 1
projection operators, optimality bounds, and negative-slope invariant consistent with Table 1 are
formalized in [`AsymptoticsAndProjection.lean`](Papers/arxiv_2212_10968/AsymptoticsAndProjection.lean).

## Section-to-Module Mapping

All declarations live in `namespace Papers.arxiv_2212_10968` and are exported through the umbrella
module [`Papers/arxiv_2212_10968.lean`](Papers/arxiv_2212_10968/).

### 1. [`Defs.lean`](Papers/arxiv_2212_10968/Defs.lean) — System Model, Utilities, BNE, Affine Strategies, and Gaussian Primitives

* **Network and Task Carriers (Section II, Figure 1, Equations (1)–(4))**:
  * `TaskId`, `task1`, `task2`: The two-task action space $\{1, 2\}$ modeled canonically as `Fin 2`.
  * `degree_pos_of_connected`, `fig1RegularGraph`, `fig1RegularGraph_isRegularOfDegree`,
    `fig1RegularGraph_connected`: Positive degree in connected graphs and the concrete 10-agent
    4-regular connected network ($N = 10$, $K = 4$).
  * `GaussianGameParams`, `priorMeasure`, `noiseVecMeasure`, `noiseMeasure`, `exogenousMeasure`,
    `obsMarginalMeasure`, `agentObs`, `realizedActions`: Product Gaussian probability space
    $(\Theta, Z)$ built from `ProbabilityTheory.gaussianReal`, with posterior shrinkage factors
    $d_t = \sigma_t^2 / (\alpha_t^2 + \sigma_t^2)$ and posterior standard deviations
    $\tilde{\sigma}_t = \sqrt{\alpha_t^2 \sigma_t^2 / (\alpha_t^2 + \sigma_t^2)}$.
* **Pairwise and Local Utilities (Section II-A, Figure 2, Equations (8)–(9))**:
  * `pairwiseUtility`, `printedPairwiseUtility`, `localUtility`, `localUtility_task1`,
    `localUtility_task2`: Pairwise coordination utility matching Figure 2 and Equation (15), the
    literal Equation (8) variant, and local graphical utility.
* **Expected Payoff, BNE, and Affine Rules (Sections II-B, III-A, III-B, IV-C, Equations (10)–(14), (26))**:
  * `Policy`, `StrategyProfile`, `expectedPayoff`, `IsBayesianNashEquilibrium`,
    `IsEpsBayesianNashEquilibrium`: Measurable policies, expected payoff, and BNE / $\varepsilon$-BNE
    predicates bridged via `isBayesianNashEquilibrium_iff_isNashEquilibriumOn` and
    `isEpsBayesianNashEquilibrium_iff_isEpsNashEquilibriumOn` to `GameTheory.IsNashEquilibriumOn` and
    `GameTheory.IsEpsNashEquilibriumOn`.
  * `affineStrategy`, `minStrategy`, `minProfile`, `minStrategy_eq_affineStrategy`: Affine
    threshold policies $\lambda^{\mathsf{T}} y \le \tau$ and minimum-measurement policy
    $\gamma^{\min}(y) = 1 \iff y_1 \le y_2$.
  * `graphDensity`, `stdNormalCdf`, `stdNormalPdf`: Regular graph density $\rho = K/N$ and standard
    Gaussian CDF $\Phi$ and density $\phi$ backed by `TauCeti.Probability.Distributions.Gaussian`.

### 2. [`BimatrixGame.lean`](Papers/arxiv_2212_10968/BimatrixGame.lean) — Proposition 1 (Section II-A) and Lemma 1 (Section V)

* **Bimatrix Game Classification (Section II-A, Figure 2, Proposition 1, Equations (5)–(8))**:
  * `bimatrixPayoff`, `IsBimatrixPureNash`, `isBimatrixPureNash_iff_isNashEquilibrium`,
    `bimatrixNashSet`: Two-player coordination game bridged to `GameTheory.IsNashEquilibrium`.
  * `bimatrixThreshold`, `bimatrixThresholdMin`, `bimatrixNashSet_eq_singleton_task1_of_lt`,
    `bimatrixNashSet_eq_pair_of_mem_Icc`, `bimatrixNashSet_eq_singleton_task2_of_gt`,
    `bimatrixNashSet_regular_regimes`, `fig1RegularGraph_bimatrixNashSet_witness`: Complete
    three-regime Nash characterization and `fig1RegularGraph` witness.
  * `pathGraph3`, `exists_connected_printedPairwiseUtility_ne`,
    `exists_connected_bimatrixNashSet_ne_of_bimatrixThresholdMin`: Connected 3-vertex unequal-degree
    counterexamples for Equation (8) and Proposition 1's $N / \min\{|\mathcal{N}_i|, |\mathcal{N}_j|\}$.
* **Standard Gaussian CDF Symmetry (Section V, Lemma 1, Equations (29)–(31))**:
  * `integral_stdNormalCdf_gaussianReal_zero`, `integral_stdNormalCdf_neg_gaussianReal`,
    `integral_stdNormalCdf_gaussianReal_zero_one`: Proof of $\mathbf{E}[\Phi(W)] = 1/2$ for
    $W \sim \mathcal{N}(0, 1)$ and general centered Gaussian laws.

### 3. [`PosteriorAndBeliefs.lean`](Papers/arxiv_2212_10968/PosteriorAndBeliefs.lean) — Gaussian Convolutions and Conjugate `condDistrib` Disintegration

* **Gaussian Convolutions and Parametric Derivatives**:
  * `integral_stdNormalCdf_sub_gaussianReal`, `integral_stdNormalPdf_sub_gaussianReal`,
    `hasDerivAt_integral_stdNormalCdf_sub`, `integral_exp_neg_sq_div_two_gaussianReal_pos`:
    Closed-form convolution $\mathbf{E}[\Phi(m - W)] = \Phi(m/\sqrt{1+v})$ and derivative.
* **Bayesian Conjugate Posterior and Measure Disintegration (Section IV-A, Equations (18)–(19))**:
  * `GaussianGameParams.posteriorMean`, `posteriorCoordMeasure`, `posteriorMeasure`,
    `posteriorCoordKernel`, `posteriorKernel`, `bayes_gaussianPDFReal_mul_eq`,
    `posterior_gaussianPDFReal_eq_bayes`, `map_agentObs_fst_exogenousMeasure`,
    `condDistrib_fst_agentObs_ae_eq`, `map_agentObs_fst_noise_exogenousMeasure`: Exact Bayes' rule
    density identity and `ProbabilityTheory.condDistrib` disintegration of $(\Theta, Y^{(i)}, Z^{(j)})$.
  * `pi_gaussianReal_map_centered_linear`, `memLp_eval_obsMarginalMeasure`,
    `integrable_eval_posteriorMeasure`: Linear combination law and coordinate integrability.

### 4. [`ConditionalPayoffs.lean`](Papers/arxiv_2212_10968/ConditionalPayoffs.lean) — Conditional Expected Utilities and Payoff Disintegration

* `neighborBelief`, `measurable_neighborBelief`: Conditional probability that a neighbor using
  policy $\gamma_j$ selects Task 1 given $Y^{(i)} = y$.
* `condExpectedUtilityTask1`, `condExpectedUtilityTask2`, `condExpectedUtilityTask1_sub_task2`,
  `condExpectedUtilityTask2_le_task1_iff`: Conditional expected utilities and Equation (16)
  best-response inequality.
* `integrable_condExpectedUtilityTask1`, `integrable_condExpectedUtilityTask2`,
  `expectedPayoff_eq_integral_obsMarginalMeasure`: Exact reduction of `expectedPayoff` on
  `exogenousMeasure N` to an `obsMarginalMeasure` integral of conditional expected utilities.

### 5. [`AffineBeliefs.lean`](Papers/arxiv_2212_10968/AffineBeliefs.lean) — Affine-Strategy Beliefs and Best-Response Optimality

* `GaussianGameParams.affineNoiseScale`, `affinePosteriorVarReal`, `affinePosteriorVar`,
  `affineBeliefArg`, `affineBeliefIntegral`, `affineBelief`, `affineBeliefIntegral_eq_affineBelief`,
  `neighborBelief_affineStrategy_eq`, `affineBelief_eq_stdNormalCdf`: Section IV-A belief reduction
  (Equations (17)–(22)) from 2D posterior integration to 1D Gaussian expectation and $\Phi$.
* `bestResponse_affine_ineq_iff`, `bestResponse_regular_homogeneous_iff`: General (Equation (23))
  and regular-network homogeneous (Equations (24)–(27)) best-response threshold inequalities.
* `affineBestResponse`, `expectedPayoff_le_affineBestResponse`,
  `isBestResponseOn_affineBestResponse`: Exact optimality of `affineBestResponse` in
  `expectedPayoff` and `GameTheory.IsBestResponseOn`.

### 6. [`DiffuseEquilibrium.lean`](Papers/arxiv_2212_10968/DiffuseEquilibrium.lean) — Diffuse Prior Regime and Theorem 1

* **Diffuse Asymptotics and 2D Margin Geometry (Section V, Equations (28), (32)–(40))**:
  * `posteriorShrinkage_tendsto_one`, `posteriorVarReal_tendsto_noiseVar`,
    `affinePosteriorVarReal_tendsto_one`, `diffuseMinBelief`,
    `affineBelief_minStrategy_tendsto_diffuseMinBelief`: Limits as $\sigma_1, \sigma_2 \to \infty$.
  * `diffuseMargin`, `printedDiffuseMargin`, `printedDiffuseMargin_neg_of_pos_density`: Margin
    $\mathcal{F}(y)$ and Equation (32) linear-sign counterexample for all $\rho > 0$.
  * `diffuseMarginSlope`, `hasFDerivAt_diffuseMargin`, `hasDerivAt_diffuseMargin_coord0`,
    `hasDerivAt_diffuseMargin_coord1`: Full 2D Fréchet derivative $\nabla\mathcal{F}(y) = \delta(y)[-1, +1]^{\mathsf{T}}$ (Equation (35)).
  * `diffuseMargin_gt_of_sub_lt`, `diffuseMargin_pos_iff`, `diffuseMargin_nonneg_iff`,
    `diffuseMargin_neg_iff`, `diffuseMargin_eq_zero_iff`, `diffuseBestResponse_eq_minStrategy`,
    `IsDiffuseBayesianNashEquilibrium`, `isDiffuseBayesianNashEquilibrium_iff_isNashEquilibriumOn`,
    `isDiffuseBayesianNashEquilibrium_minProfile`: Directional monotonicity, strict sign behavior
    ($\mathcal{F}(y) < 0 \iff y_2 < y_1$, $\mathcal{F}(y) = 0 \iff y_1 = y_2$), and diffuse BNE.
* **Finite-Variance `expectedPayoff` Equilibrium Theorems (Section III-B, Theorem 1)**:
  * `isBayesianNashEquilibrium_minProfile_of_eq`, `fig1RegularGraph_isBayesianNashEquilibrium_minProfile`:
    Exact `expectedPayoff` BNE of `minProfile N` whenever $d_1 = d_2$, with `fig1RegularGraph`
    witness.
  * `isEpsBayesianNashEquilibrium_minProfile_tendsto_zero`: Theorem 1 proved directly on the
    finite-variance `expectedPayoff` game — for any fixed noise $\alpha_t > 0$ and connected
    $K$-regular graph with $N > 1$, as $\sigma_1, \sigma_2 \to \infty$, `minProfile N` is
    eventually an $\varepsilon$-BNE for every $\varepsilon > 0$.

### 7. [`SwitchingCurve.lean`](Papers/arxiv_2212_10968/SwitchingCurve.lean) — Non-Diffuse Switching Curve and Theorem 2

* `GaussianGameParams.homogNoiseScale`, `homogPosteriorVar`, `switchingFunG1`, `switchingFunG2`,
  `switchingFunG`, `switchingZeroSet`, `existsUnique_switchingFunG_eq_zero`, `switchingCurve`:
  Non-diffuse switching functions (Equations (41)–(49)) bridged to `affineBelief` and unique
  existence of $g(y_2)$.
* `nonDiffuseBestResponse`, `nonDiffuseBestResponse_eq_ite_switchingCurve`,
  `expectedPayoff_le_nonDiffuseBestResponse`, `isBestResponseOn_nonDiffuseBestResponse`,
  `expectedPayoff_le_switchingCurve`, `isBestResponseOn_switchingCurve`: Best-response threshold rule
  and exact `expectedPayoff` / `GameTheory.IsBestResponseOn` optimality.
* `partialDeriv_xi_switchingFunG_neg`, `partialDeriv_y2_switchingFunG_pos`,
  `strictMono_switchingCurve`, `continuous_switchingCurve`, `hasDerivAt_switchingCurve`,
  `deriv_switchingCurve_pos`, `strictMono_switchingCurve_of_isRegularOfDegree`,
  `strictMono_switchingCurve_of_connected_regular`: Theorem 2 establishing strict monotonicity and
  implicit derivative $g'(y_2) > 0$ (Equations (50)–(51)).

### 8. [`AsymptoticsAndProjection.lean`](Papers/arxiv_2212_10968/AsymptoticsAndProjection.lean) — Asymptotics, Example 1, $L^2$ Projections, and Algorithm 1

* **Asymptotic Slope and Non-Linearity Characterization (Section VI, Figure 4)**:
  * `GaussianGameParams.abs_posteriorShrinkage_switchingCurve_sub_lt`,
    `abs_switchingCurve_sub_asymptotic_lt`, `tendsto_switchingCurve_div_atTop`,
    `tendsto_switchingCurve_div_atBot`, `exists_affine_switchingCurve_iff`: Strip bound
    $|g(y_2) - (d_2/d_1) y_2| < 1/(\rho d_1)$, asymptotic slope $d_2/d_1$, and affine iff
    $a_1 + a_2 = 0$.
* **Example 1 (Section VI)**:
  * `example1Params`, `example1Weights`, `example1Threshold`, `example1Density`,
    `example1_asymptotic_slope`, `example1_switchingCurve_zero`,
    `example1_switchingCurve_strictMono`, `example1_switchingCurve_not_affine`,
    `example1_switchingCurve_of_isRegularOfDegree`, `example1_switchingCurve_fig1RegularGraph`:
    General 10-agent 4-regular network theorem and connected `fig1RegularGraph` witness.
* **Population & Empirical $L^2$ Projections and Algorithm 1 (Section VI-A, Equations (52)–(53))**:
  * `GaussianGameParams.obs2Var`, `obs2Measure`, `obsMarginalMeasure_map_snd`,
    `memLp_switchingCurve_obs2Measure`, `populationProjError`, `populationAffineProj`,
    `populationProjError_eq_add_sq`, `populationProjError_populationAffineProj_le`,
    `populationProjError_eq_iff`, `populationAffineProj_fst_pos_of_strictMono`: Marginal $Y_2$ law
    bridged to `obsMarginalMeasure`, unique population $L^2$ optimality, and slope positivity for
    strictly increasing curves.
  * `empiricalProjError`, `empiricalAffineProj`, `empiricalProjError_eq_olsRSS`,
    `empiricalProjError_empiricalAffineProj_le`, `empiricalProjError_eq_iff`,
    `empiricalAffineProj_fst_pos_of_strictMono`: Empirical least-squares projection built directly on
    `ProbabilityTheory.olsSlope` / `olsIntercept` / `olsRSS` (`SimpleOLS`).
  * `printedAlgorithm1Step`, `printedAlgorithm1Step_sign_counterexample`, `algorithm1Step`,
    `algorithm1Iter`, `algorithm1Step_invariant`, `algorithm1Iter_invariant`,
    `empiricalProjError_neg_algorithm1Step_le`: Literal Equation (53) step, sign counterexample on
    Example 1, and sign-consistent iterative update preserving $a_2 < 0$.
