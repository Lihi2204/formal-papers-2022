# Multidimensional Radially Symmetric Solutions of the Repulsive Euler–Poisson Equations (`arXiv:2201.11099v2`)

Lean 4 formalization of Olga S. Rozanova, *"On the behavior of multidimensional radially symmetric
solutions of the repulsive Euler-Poisson equations"* (`Radial_EP_5.tex`, `arXiv:2201.11099v2`, DOI
`10.1016/j.physd.2022.133578`).

## Source & Attribution

- **Title**: *On the behavior of multidimensional radially symmetric solutions of the repulsive Euler-Poisson equations* (source-package metadata title: *On the behavior of multidimensional axisymmetric solutions of the repulsive Euler-Poisson equations*)
- **Author(s)**: Olga S. Rozanova
- **Copyright**: Copyright © 2022 Olga S. Rozanova (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.11099 (`arXiv:2201.11099v2`, `Radial_EP_5.tex`); DOI: https://doi.org/10.1016/j.physd.2022.133578; arXiv math-ph
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, PDE/ODE bridges, positive theorems, repairs/counterexamples, and
disproofs are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). Conditional proofs of the three refuted statements and downstream claims
that depend on those refuted statements are omitted (see `## Refuted Key Results` and
`## Formalization Notes`). In addition, the paper's numerical Runge–Kutta computations and plots
(Figures 1–2 and Section 5 numerical remarks, `Radial_EP_5.tex:886-945`) are purely numerical;
Theorem 1 Part 1 is proved analytically for all $d \ge 2$, $d \ne 4$ by establishing
real-analyticity and non-constancy of the characteristic period `ampPeriod d`.

## Refuted Key Results

- **Theorem 1 (`Radial_EP_5.tex:235`, `arXiv:2201.11099v2` — Theorem 1 Part 2 asymptotic affinity)**:
  Refuted by `Papers.arxiv_2201_11099.not_mainTheorem_asymptotic_affine` (and
  `Papers.arxiv_2201_11099.not_proposition1_asymptotic_affine`); see `## Formalization Notes`.
  Downstream claims omitted (depend on refuted Theorem 1): asymptotic affinity for globally smooth
  non-affine solutions (`Radial_EP_5.tex:235-238`) and Section 6 asymptotic convergence restatements
  (`Radial_EP_5.tex:948-951`, `1046-1048`).
- **Proposition 1 (`Radial_EP_5.tex:816`, `arXiv:2201.11099v2` — Proposition 1 Part 2 asymptotic affinity)**:
  Refuted by `Papers.arxiv_2201_11099.not_proposition1_asymptotic_affine`; see
  `## Formalization Notes`.
  Downstream claims omitted (depend on refuted Proposition 1): asymptotic affinity of globally
  smooth small perturbations of `(0, 0)` (`Radial_EP_5.tex:816-818`).
- **Proposition 2 (`Radial_EP_5.tex:1010`, `arXiv:2201.11099v2` — Proposition 2)**:
  Refuted by `Papers.arxiv_2201_11099.not_prop2_compact_small` and
  `Papers.arxiv_2201_11099.prop2_s_nondecay_periodic`; see `## Formalization Notes`. (Sharp
  global smoothness under uniform weighted smallness `|r τ'(r)| ≤ δ` on `[0, ∞)` is proved in
  `Papers.arxiv_2201_11099.prop2_global_smooth_of_spatial_small` and
  `Papers.arxiv_2201_11099.prop2_affine_vel_global_smooth`.)
  Downstream claims omitted (depend on refuted Proposition 2): literal global smoothness under
  compact-subset $C^1$-smallness alone (`Radial_EP_5.tex:1006-1014`) and exponential decay of
  $s(t) = G_r(t, r(t))$ (`Radial_EP_5.tex:1036`).

## Formalization Notes

### 1. Asymptotic Affinity in Theorem 1 Part 2 and Proposition 1 Part 2 (`Radial_EP_5.tex:235-238`, `816-818`, `948-951`, `1046-1048`, `arXiv:2201.11099v2`)

- **Compiled statement**: Theorem 1 (`Radial_EP_5.tex:235-238`) asserts that if a
  solution of the reduced cold-plasma Cauchy problem for `d ≥ 2`, `d ≠ 4` is globally smooth
  in time, then it is either affine or tends in the $C^1$-norm on each compact subset of
  $[0, \infty)$ to an affine solution as $t \to \infty$. Proposition 1
  (`Radial_EP_5.tex:816-818`) asserts the same for arbitrarily small perturbations of the
  zero stationary state, and Section 6 (`Radial_EP_5.tex:948-951`, `1046-1048`) restates this
  asymptotic convergence for globally smooth simple waves.
- **Mathematical note**: For every $d \ge 2$ and every $\varepsilon > 0$, there exist $C^2([0,\infty))$
  simple-wave initial data $(F_0, G_0)$ with $C^2$-norm strictly less than $\varepsilon$ that
  generate a global $C^2$ radial solution $(F, G, n, \Phi)$ with strictly positive density $n > 0$
  and amplitude $|F|, |G| < \varepsilon$, obtained by radially varying the phase $\tau(r)$ along a
  small nontrivial periodic characteristic orbit $\gamma$ of period $T > 0$ (with $\tau$ smooth and
  $\tau'$ compactly supported on $[1, 2]$). Because characteristics starting in the non-constant
  region travel along periodic loops and return to their starting radius $r_0$ at $t = k T$
  ($k \in \mathbb{N}$), the solution stays uniformly bounded away from every affine matrix field
  $(\mathfrak{V}(t)\mathbf{x}, \mathfrak{E}(t)\mathbf{x})$ on `Metric.closedBall 0 2` (and from
  every radially constant profile $(f(t), g(t))$ on $[0, 2]$) at all $t = k T \to \infty$, and its
  spatial derivatives $(F_r, G_r)$ do not decay to zero.
- **Formalization**:
  - `Papers.arxiv_2201_11099.not_proposition1_asymptotic_affine` (`AsymptoticDisproof.lean`)
  - `Papers.arxiv_2201_11099.not_mainTheorem_asymptotic_affine` (`AsymptoticDisproof.lean`)
  - `Papers.arxiv_2201_11099.prop2_s_nondecay_periodic` (`SimpleWaves.lean`)
- **Downstream claims omitted (depend on refuted Theorem 1 and Proposition 1)**: The
  asymptotic-affinity assertion of Theorem 1 Part 2, the asymptotic-affinity assertion of
  Proposition 1 Part 2, and the Section 6 asymptotic affinity restatements
  (`Radial_EP_5.tex:948-951`, `1046-1048`). (The blow-up halves of Theorem 1 and
  Proposition 1 are sound and formalized in full, as is the compact-support/decay
  obstruction for simple-wave data at `Radial_EP_5.tex:1044-1046`.)

### 2. Proposition 2 Under Compact $C^1$-Smallness and Exponential Decay (`Radial_EP_5.tex:1006-1014`, `1036`, `arXiv:2201.11099v2`)

- **Compiled statement**: Lines 1006–1008 define a perturbation as small if the $C^1$-norm of the
  difference from the reference solution is small on every compact subset of $[0, \infty)$.
  Proposition 2 (`Radial_EP_5.tex:1010-1014`) states that a sufficiently small
  simple-wave perturbation of $(\mathbf{E}_0 = 0, \mathbf{V}_0 = \beta \mathbf{r})$,
  $\beta \ne 0$, generates a solution without finite-time blow-up, and line 1036 states that
  $s(t) = G_r(t, r(t))$ tends exponentially to zero.
- **Mathematical note**:
  1. Compact-subset $C^1$-smallness (even global $C^1$-smallness of $(F_0 - \beta, G_0)$ on
     $[0, \infty)$) does not control the weighted quantity $|r \tau'(r)|$ in the Jacobian factor
     $q(t) = 1 + r_0 \tau'(r_0)(F(t + \tau(r_0)) - F(\tau(r_0)))$ when perturbations are supported at
     sufficiently large radius $r_0$. Hence arbitrarily $C^1$-small compactly supported simple-wave
     perturbations of $(0, \beta)$ can still vanish in $q(t)$ and blow up in finite time.
  2. For non-affine global phase-shift perturbations (`τ'(r₀) ≠ 0`, `(G_b, F_b) ≠ (0, 0)`), the
     characteristic derivative $s(t) = G_r(t, r(t))$ is $T$-periodic and non-zero at `t = k T`
     whenever $F(\tau(r_0)) \ne 0$, so $s(t)$ does not converge to $0$ as $t \to \infty$.
- **Formalization**:
  - Disproof under compact/global $C^1$-smallness:
    `Papers.arxiv_2201_11099.not_prop2_compact_small` (`SimpleWaves.lean`)
  - Disproof of $s(t) \to 0$:
    `Papers.arxiv_2201_11099.prop2_s_nondecay_periodic` (`SimpleWaves.lean`)
  - Sharp repair under uniform control of $|r \tau'(r)| \le \delta$ on $[0, \infty)$:
    `Papers.arxiv_2201_11099.prop2_global_smooth_of_spatial_small` and
    `Papers.arxiv_2201_11099.prop2_affine_vel_global_smooth` (`SimpleWaves.lean`)

### 3. Spatial Uniformity in Lemma 5 and Lemma 6 (`Radial_EP_5.tex:489-507`, `544-558`, `arXiv:2201.11099v2`)

- **Compiled statement**: Lemma 5 (`Radial_EP_5.tex:489-507`) asserts that a solution to the polar
  Cauchy problem with bounded density belongs to $C^1([0, t_*) \times \bar{\mathbb{R}}_+)$ if and
  only if $\mathcal{D}$ and $\lambda$ are bounded on $[0, t_*) \times \bar{\mathbb{R}}_+$. Lemma 6
  (`Radial_EP_5.tex:544-558`) deduces global boundedness of $\mathcal{D}$ and $\lambda$ and
  existence of a $C^1$ solution on $[0, t_*)$ from boundedness of $(u, v)$ along each
  characteristic.
- **Mathematical note**: On the noncompact spatial domain $[0, \infty)$, a $C^1$ solution with globally
  bounded positive density need not have globally bounded radial derivatives $r F_r$ and $r G_r$, so
  $\mathcal{D}$ can be unbounded on $[0, t_*) \times [0, \infty)$. Consequently, in the formalized
  continuation and reconstruction theorems (`polarSol_extend_of_div_bdd` for Lemma 5 and
  `polarSol_exists_of_uv_solOn` for Lemma 6), uniform initial-data boundedness hypotheses
  ($G_0(r) \le 1/d - \delta$ and $|F_0(r)| \le M$ for $\delta > 0$, plus $-M \le G_0(r)$ in
  `polarSol_extend_of_div_bdd`) are added so that characteristics remain proper, and the divergence
  bounds on $\mathcal{D}$ and $\lambda$ in `polarSol_exists_of_uv_solOn` are restricted to compact
  rectangles $[0, t'] \times [0, R]$ ($t' \in [0, t_*)$, $R \in \mathbb{R}$), while relaxing the
  $(u, v)$ boundedness assumption to existence of $(u, v)$ on $[0, t_*)$.
- **Counterexample & Repair**:
  - Counterexample (`d = 2`): `Papers.arxiv_2201_11099.not_lemmaP4_unbounded_noncompact`
    (`DerivativeDynamics.lean`)
  - Compact-rectangle forward bound, continuation, and reconstruction:
    `Papers.arxiv_2201_11099.polarSol_div_bddOn_compact`,
    `Papers.arxiv_2201_11099.polarSol_extend_of_div_bdd`, and
    `Papers.arxiv_2201_11099.polarSol_exists_of_uv_solOn` (`DerivativeDynamics.lean`)

### 4. Hill/Floquet Discriminant in Section 5 (`Radial_EP_5.tex:730-746`, `862-879`, `907-908`, `923-926`, `933-934`, `arXiv:2201.11099v2`)

- **Compiled statement**: Section 5 analyzes the Hill equation via the normalized
  fundamental solution $z(t)$ with $z(0) = 1$, $z'(0) = 0$ and claims $z(T) = \cosh(\mu T) > 1$ for
  $d \ge 2$, $d \ne 4$ (with expansion $z_2(T) = 4\pi^2 w^2 \varepsilon^2 + o(\varepsilon^2)$ near
  the origin, implying exponential Floquet growth of $P(t)$).
- **Mathematical note**: Because the variational equation along a periodic orbit of the autonomous planar
  characteristic ODE always admits the tangential $T$-periodic solution
  $(p_1, p_2) = (\dot{F}, \dot{G}) = (-F^2 - G, F(1 - d G))$, the normalized function
  $z(t) = (F(t)^2 + G(t)) G_+^{-1} \exp(\frac{d+2}{2} \int_0^t F(\tau)\,d\tau)$ is strictly
  $T$-periodic, so $z(T) = 1$ and $z'(T) = 0$ identically for every $G_+ \in (0, 1/d)$ and every
  $d \ge 2$; the Hill discriminant equals $2$ identically.
- **Formalization**:
  - `Papers.arxiv_2201_11099.periodic_hillFundamentalZ`,
    `Papers.arxiv_2201_11099.hillFundamentalZ_period_eq_one`,
    `Papers.arxiv_2201_11099.not_hillFundamentalZ_period_gt_one`, and
    `Papers.arxiv_2201_11099.hillDiscriminant_radon_eq_two` (`RadonLinearization.lean`)
  - Rigorous proof of Theorem 1 Part 1 and Proposition 1 Part 1 via secular
    linear growth generated by non-zero period derivative $T'(G_+) \ne 0$ and real-analyticity of
    `ampPeriod d`:
    `Papers.arxiv_2201_11099.exists_pos_radon_q_eq_zero_of_deriv_ampPeriod_ne_zero`
    (`RadonLinearization.lean`), `Papers.arxiv_2201_11099.analyticOnNhd_ampPeriod` and
    `Papers.arxiv_2201_11099.exists_non_simpleWave_turning_point` (`PeriodAnalyticity.lean`),
    and `Papers.arxiv_2201_11099.mainTheorem_blowup_finite_time` /
    `Papers.arxiv_2201_11099.proposition1_small_deviation_blowup` (`MainTheorem.lean`).

### 5. Sign of the Determinant Evolution ODE in Section 5.4 (`Radial_EP_5.tex:766`, `arXiv:2201.11099v2`)

- **Compiled statement**: Line 766 states $\dot{\Delta} = ((d + 3)F + r F_r)\Delta$ along
  characteristics.
- **Mathematical note**: Differentiating $\Delta = F_r G_t - F_t G_r$ using the polar PDE system yields the
  opposite sign: $\dot{\Delta} = -((d + 3)F + r F_r)\Delta$. Note that the invariance $\Delta(0, r_0) = 0 \implies \Delta(t, r(t)) = 0$ (`Radial_EP_5.tex:769`) remains valid under the corrected sign.
- **Counterexample & Repair**:
  - Counterexample (`d = 2`): `Papers.arxiv_2201_11099.not_simpleWaveDet_ode_positive_sign`
    (`DeterminantAndDensity.lean`)
  - Corrected ODE and propagation:
    `Papers.arxiv_2201_11099.simpleWaveDet_along_char_hasDerivWithinAt`
    (`DeterminantAndDensity.lean`) and `Papers.arxiv_2201_11099.simpleWaveDet_zero_along_char_of_init`
    (`MainTheorem.lean`)

### 6. Constant Factor in Example 1 (`Radial_EP_5.tex:973-982`, `arXiv:2201.11099v2`)

- **Compiled statement**: Starting from $G_0(r) = \frac{1}{4} e^{-a^2 r^2}$ and the 2D first integral
  with $C_2 = -2$, line 973 states $F_0^2(r) = \frac{1}{2} R(r)$, lines 978–980 print
  $F_0(r) = \pm \frac{1}{2}\sqrt{R(r)}$ (where $R(r) = 1 - e^{-a^2 r^2} + (\frac{1}{2} e^{-a^2 r^2} - 1)\ln(1 - \frac{1}{2} e^{-a^2 r^2})$), and line 982 states $F_0(r) \to \pm \frac{1}{2}$ as $r \to \infty$.
- **Mathematical note**: Taking the square root of $\frac{1}{2} R(r)$ yields $\pm \sqrt{\frac{1}{2} R(r)}$
  rather than $\pm \frac{1}{2}\sqrt{R(r)}$, and the $r \to \infty$ limit is $\pm 1/\sqrt{2}$ rather
  than $\pm \frac{1}{2}$. The literal expression $\pm \frac{1}{2}\sqrt{R(r)}$ fails the 2D first integral
  with $C_2 = -2$ and fails the simple-wave compatibility equation `simpleWaveInitDet = 0`.
- **Counterexample & Repair**:
  - Counterexample: `Papers.arxiv_2201_11099.not_example1_literal_simpleWave` (`SimpleWaves.lean`)
  - Sharp repair: `Papers.arxiv_2201_11099.example1_sharp_properties` (`SimpleWaves.lean`)

### 7. Classical Continuity of Continuity-Equation Flux in `IsEulerPoissonSolOn` (`Radial_EP_5.tex:181-185`, `249-250`, `arXiv:2201.11099v2`)

- **Compiled statement**: Section 1 (`Radial_EP_5.tex:181-185`) assumes classical
  "sufficiently smooth" solutions of the Euler–Poisson system (Eq. (1)) and reduces the
  radial continuity equation $\partial_t n + \operatorname{div}(n\mathbf{V}) = 0$ to the polar
  equation for $G_t + F r G_r = F - d F G$ via differentiation under the divergence integral.
- **Mathematical note**: `IsEulerPoissonSolOn` encodes this classical space-time regularity by
  requiring joint $(t, \mathbf{x})$-continuity of $\operatorname{div}(n \mathbf{V})$ on
  $I \times \mathbb{R}^d$ (justifying Leibniz differentiation under the radial volume integral
  in the reverse Euler–Poisson bridge `EulerPoissonBridge.lean`), without adding any extra
  hypothesis outside `IsEulerPoissonSolOn` in the Euler–Poisson blow-up statements
  (`mainTheorem_eulerPoisson_blowup_finite_time`, `mainTheorem_eulerPoisson_blowup_nonSimpleWave`,
  and `proposition1_small_deviation_blowup` in `MainTheorem.lean`). This joint continuity is
  proved automatic for radial solutions with $F \in C^1$, $G \in C^2$ in
  `isEulerPoissonSolOn_radialField` (`EulerPoissonSystem.lean`) and
  `continuousOn_div_flux_of_contDiffOn_two` (`EulerPoissonBridge.lean`).

### 8. Matrix Dimension Indices in Theorem 2 (`Radial_EP_5.tex:598-610`, `arXiv:2201.11099v2`)

- **Compiled statement**: In the Radon lemma (Theorem 2, Eqs. (22)–(23)), the parenthetical
  dimension annotations describe $W$ and $M_{21}$ as $(n \times m)$, $M_{12}$ as $(m \times n)$,
  and $Y = (\mathfrak{Q}; \mathfrak{P})$ as $(n \times (n+m))$ with $\mathfrak{P}$ $(n \times m)$,
  while keeping $M_{11}$ as $(n \times n)$ and $M_{22}$ as $(m \times m)$.
- **Mathematical note**: Conformable block multiplication in
  $\dot{W} = M_{21} + M_{22} W - W M_{11} - W M_{12} W$ and $\dot{Y} = M Y$ requires the
  transposed index pairing ($W, M_{21}, \mathfrak{P}$ of size $m \times n$, $M_{12}$ of size
  $n \times m$, and $Y$ of size $(n+m) \times n$). The formalization uses these conformable
  dimensions via `PaperLib.Analysis.ODE.MatrixRiccati` (`RadonLinearization.lean`).

## Module Map

- [RadialCalculus.lean](Papers/arxiv_2201_11099/RadialCalculus.lean): Euclidean differential operators (`euclideanGrad`,
  `euclideanDiv`, `euclideanLaplacian`, `convectiveDeriv`, `crossProd3`, `euclideanCurl3`),
  origin-global `C¹` calculus of `radialField`, `radialPotential`, and velocity Jacobian minors
  (`𝒟`, `λ`, and `J`).
- [EulerPoissonSystem.lean](Papers/arxiv_2201_11099/EulerPoissonSystem.lean): Classical PDE predicates (`IsEulerPoissonSolOn`,
  `IsColdPlasmaEMSolOn`, `IsColdPlasmaSolOn`, `IsPolarColdPlasmaSolOn`), initial data
  `IsInitialData`, Definition 1 (`IsAffineFieldOn`, `IsAffineColdPlasmaSolOn`), Definition 2
  (`IsSimpleWaveSolOn`, `IsSimpleWaveInitData`), and benchmark witnesses.
- [CharacteristicSystem.lean](Papers/arxiv_2201_11099/CharacteristicSystem.lean): Characteristic ODE for `(G, F)`,
  first integrals (`phaseConst2`, `phaseConstGen`), Newtonian energy potential, and Lemma 1
  (`lt_inv_dim_of_pos_density`).
- [Characteristics.lean](Papers/arxiv_2201_11099/Characteristics.lean): Global characteristic flow `charTraj`, Lemma 2
  boundedness characterization (plus `d = 1` threshold), and Lemma 3
  quadrature period formula and zero-mean velocity oscillation.
- [PeriodAsymptotics.lean](Papers/arxiv_2201_11099/PeriodAsymptotics.lean): Lemma 4 exact `2π` periods for
  `d = 1, 4`, small-amplitude period asymptotics, and high-amplitude limit
  `T → π √d`.
- [PeriodAnalyticity.lean](Papers/arxiv_2201_11099/PeriodAnalyticity.lean): Real-analyticity of `energyPeriod d` and
  `ampPeriod d`, finiteness of critical points of `ampPeriod d` when `d ≥ 2, d ≠ 4`, and
  turning-point selection for non-simple-wave data.
- [CharacteristicFlow.lean](Papers/arxiv_2201_11099/CharacteristicFlow.lean): Characteristic curves `charRadiusCurve`,
  variational Jacobian `(q, p₁, p₂)` solving the linear variational ODE, density ratio formula, and
  derivative ODEs for `(u, v)` and `(λ, 𝒟)`.
- [RadonLinearization.lean](Papers/arxiv_2201_11099/RadonLinearization.lean): Radon lemma (Theorem 2 via
  `PaperLib.Analysis.ODE.MatrixRiccati`), Hill reduction, proof of `z(T) = 1` and
  Hill discriminant `2` (refuting `z(T) > 1`), and finite-time zero of `q(t)` whenever
  `T'(G_+) ≠ 0`.
- [DerivativeDynamics.lean](Papers/arxiv_2201_11099/DerivativeDynamics.lean): Compact divergence bounds, inverse
  reconstruction from `q > 0` or bounded `(u, v)`, continuation past `t_*`, counterexample
  `not_lemmaP4_unbounded_noncompact` to noncompact Lemma 5, and affine global smoothness
  corollary (Corollary 1).
- [EulerPoissonBridge.lean](Papers/arxiv_2201_11099/EulerPoissonBridge.lean): Reverse bridge from radial Euler–Poisson
  solutions to `IsPolarColdPlasmaSolOn`.
- [DeterminantAndDensity.lean](Papers/arxiv_2201_11099/DeterminantAndDensity.lean): Sign repair and counterexample
  for the Section 5.4 determinant ODE $\dot{\Delta} = -((d + 3)F + r F_r)\Delta$, plus Section 7
  characteristic density blow-up (`v → -∞`, `λ → -∞`, `n → +∞`).
- [SimpleWaves.lean](Papers/arxiv_2201_11099/SimpleWaves.lean): Scalar simple-wave PDE, Example 1
  (`1 / √2` repair and literal counterexample), Bernoulli ODE, disproof
  `not_prop2_compact_small`, sharp repair `prop2_global_smooth_of_spatial_small`, and
  `prop2_s_nondecay_periodic`.
- [MainTheorem.lean](Papers/arxiv_2201_11099/MainTheorem.lean): Theorem 1 Part 1 (finite-time blow-up in polar,
  cold-plasma, and Euler–Poisson formulations), Section 5.4 `simpleWaveDet = 0` invariance,
  Proposition 1 Part 1, and Section 7 density blow-up.
- [AsymptoticDisproof.lean](Papers/arxiv_2201_11099/AsymptoticDisproof.lean): Section 6 compact-support/decay obstruction,
  `C²` phase-shift regularity, and disproofs `not_proposition1_asymptotic_affine` and
  `not_mainTheorem_asymptotic_affine`.
