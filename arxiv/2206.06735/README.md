# V-Shaped Action Functional with Delay (`arXiv:2206.06735v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Urs Frauenfelder, *"V-shaped action functional with delay"*,
`arXiv:2206.06735v1` (*Regular and Chaotic Dynamics*, 2023), proved under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems or conditional
hypotheses.

## Formalization Notes

The notes below record three mathematical statement discrepancies identified while formalizing Urs
Frauenfelder, *"V-shaped action functional with delay"*, `arXiv:2206.06735v1`
(`https://arxiv.org/abs/2206.06735`, *Regular and Chaotic Dynamics*, 2023, DOI
`10.1134/s1560354723510020`). For each item below, every standing assumption of the paper is
satisfied on the closed contact three-sphere $(S^3, \alpha_{\mathrm{std}})$ equipped with its
standard SFT-like almost complex structure $J_{\mathrm{std}}$ on $\mathbb{R} \times S^3$
(`PaperLib/Geometry/Contact/SphereThreeSymplectization.lean`), a counterexample to the literal
formula is proved in `Papers/arxiv_2206_06735/SphereThreeCounterexamples.lean`, and the sharp
amended statement is proved in `Papers/arxiv_2206_06735/ModuliBijection.lean` and
`Papers/arxiv_2206_06735/CylinderLaplacian.lean` under standard Lean axioms.

---

### 1. Theorem 1.3 (`main.tex` lines 204–206) and Step 2 (`main.tex` lines 538–543): Lower-Bound Condition on the Delay Factor for Injectivity of $\Pi_*$

- **Compiled location**: Section 1, Theorem 1.3 (lines 204–206) and Section 4, Step 2
  (lines 538–543) of `main.tex` (`arXiv:2206.06735v1`).
- **Statement in `arXiv:2206.06735v1`**: Theorem 1.3 states that $\Pi_* \colon \mathcal{M}_1 \to
  \mathcal{M}_3$ is a bijection on the moduli space $\mathcal{M}_1$ of all finite-energy solutions
  of Eq. (4). In Step 2 (lines 539–543), from $\partial_s \rho + \rho = 0$ (so $\rho(s) =
  \rho_0 e^{-s}$), the proof concludes $\rho_0 = 0$ solely from finite energy of $w = \rho_* v$.
- **Mathematical analysis**: For a normalized cylinder $u \in \mathcal{M}_3$ and $\rho(s) = \rho_0
  e^{-s}$, the slice energy of $v = \rho_* u$ satisfies
  $$g_J(\partial_s v_s, \partial_s v_s) = e^{\rho_0 e^{-s}}\!\left(g_J(\partial_s u_s, \partial_s
  u_s) + \rho_0^2 e^{-2s}\right).$$
  When $\rho_0 > 0$, $e^{\rho_0 e^{-s}}$ grows super-exponentially as $s \to -\infty$ and the
  integral diverges, ruling out $\rho_0 > 0$. However, when $\rho_0 < 0$ (for example $\rho_0 = -1$
  over a stationary Reeb orbit $u(s, t) = (0, \gamma_1(t))$), the factor $e^{-e^{-s}}$ decays
  super-exponentially as $s \to -\infty$, and the total energy is exact and finite:
  $$\int_{-\infty}^{\infty} e^{2\pi - e^{-s}} e^{-2s}\,ds = e^{2\pi} \int_0^{\infty} u e^{-u}\,du
  = e^{2\pi} < \infty.$$
  Thus $v_0(s, t) = (2\pi, \gamma_1(t))$ and $v_1(s, t) = (2\pi - e^{-s}, \gamma_1(t))$ are two
  distinct finite-energy solutions in $\mathcal{M}_1$ with $\Pi_*(v_1) = \Pi_*(v_0)$ (note that
  $v_1$ has $\tau(v_1)(s) = 2\pi - e^{-s} \to -\infty$ as $s \to -\infty$, so $v_1$ does not
  converge to a critical point at $-\infty$).
- **Formalized counterexample**: `Papers.arxiv_2206_06735.hopfStationaryCyl_mem_moduliSpaceOne`,
  `Papers.arxiv_2206_06735.hopfDecayingShiftCyl_mem_moduliSpaceOne`,
  `Papers.arxiv_2206_06735.cylProj_hopfDecayingShiftCyl_eq_cylProj_hopfStationaryCyl`,
  `Papers.arxiv_2206_06735.hopfDecayingShiftCyl_ne_hopfStationaryCyl`, and
  `Papers.arxiv_2206_06735.not_injOn_cylProj_moduliSpaceOne`.
- **Sharp amended theorem**: On the unrestricted moduli space $\mathcal{M}_1$, $\Pi_*$ is
  surjective onto $\mathcal{M}_3$ (`Papers.arxiv_2206_06735.surjective_cylProj_moduliSpaceOne`);
  restricting $\mathcal{M}_1$ to `ModuliSpaceOneBounded` ($\mathcal{M}_1^{\mathrm{bdd}}$, where
  $\tau(s)$ is bounded below on $\mathbb{R}$ — which holds automatically for every trajectory
  converging to a critical point as $s \to -\infty$ by `one_sub_actionOne_atBot_le_exp_cylTau`)
  rules out $\rho_0 < 0$ as well and yields the canonical bijection
  $\mathcal{M}_1^{\mathrm{bdd}} \simeq \mathcal{M}_3$
  (`Papers.arxiv_2206_06735.moduliSpaceOneBoundedEquivModuliSpaceThree`).

---

### 2. Section 4 (Eqs. (17)–(18) and $\rho_v$, `main.tex` lines 466–500): Sign of the Delay Term in the Vertical Shift ODE

- **Compiled location**: Section 4, lines 466–500 (Eq. (17) at line 474, Eq. (18) at line 484,
  monotonicity remark at line 487, and formula for $\rho_v$ at line 500) of `main.tex`
  (`arXiv:2206.06735v1`).
- **Statement in `arXiv:2206.06735v1`**: Starting from the translated equation
  $\partial_s w + J(w)(\partial_t w + (\mathcal{A}_3(v) + \partial_s \rho) R(w)) = 0$ (line 462),
  line 466 equates $+(\mathcal{A}_3(v_s) + \partial_s \rho(s))$ to $+\ln(\int_0^1 e^{r + \rho}\,dt)
  = +\rho(s)$, obtaining $\partial_s \rho(s) = \rho(s) - \mathcal{A}_3(v_s)$ (Eq. (17)),
  $\partial_s \sigma = \sigma - \partial_s \mathcal{A}_3(v_s)$ (Eq. (18)), and $\rho_v:=
  \mathcal{A}_3(v) + D^{-1}(-\partial_s \mathcal{A}_3(v))$ (line 500).
- **Mathematical analysis**: In the delay gradient flow equation (4) (line 109), the Reeb
  coefficient carries a minus sign:
  $$\partial_s w + J(w)\!\left(\partial_t w - \ln\!\left(\int_0^1 e^{r + \rho}\,dt\right)
  R(w)\right) = 0.$$
  Matching $+(\mathcal{A}_3(v_s) + \partial_s \rho(s))$ against $-\ln(\int_0^1 e^{r + \rho}\,dt) =
  -\rho(s)$ yields the damped ODE
  $$\partial_s \rho(s) = -\rho(s) - \mathcal{A}_3(v_s),$$
  and for $\sigma(s) = \rho(s) + \mathcal{A}_3(v_s)$ (where $\partial_s \mathcal{A}_3(v_s) =
  -g_J(\partial_s v_s, \partial_s v_s) \le 0$ along the negative gradient flow) gives
  $(\partial_s + 1)\sigma(s) = \partial_s \mathcal{A}_3(v_s)$, inverted by the causal exponential
  convolution $\rho_v(s) = -\mathcal{A}_3(v_s) - \int_{-\infty}^s e^{u - s} g_J(\partial_u v_u,
  \partial_u v_u)\,du$. On the stationary normalized Hopf cylinder $v_{\mathrm{norm}}(s, t) =
  (0, \gamma_1(t)) \in \mathcal{M}_3$, one has $\mathcal{A}_3(v_{\mathrm{norm}}) \equiv -2\pi$ and
  $\partial_s \mathcal{A}_3(v_{\mathrm{norm}}) \equiv 0$; the literal formula gives
  $\rho_{\mathrm{lit}} \equiv -2\pi$, which solves $\partial_s \rho = \rho - \mathcal{A}_3(v)$ yet
  produces $(-2\pi, \gamma_1(t)) \notin \mathcal{M}_1$ (since $\partial_t \gamma_1 = +2\pi
  R(\gamma_1) \neq -2\pi R(\gamma_1)$), whereas $\rho_v \equiv +2\pi$ produces $(+2\pi, \gamma_1)
  \in \mathcal{M}_1^{\mathrm{bdd}}$.
- **Formalized counterexample**: `Papers.arxiv_2206_06735.hopfNormalizedCyl_mem_moduliSpaceThree`,
  `Papers.arxiv_2206_06735.hasDerivAt_hopfLiteralShift_eq_sub_actionThree`,
  `Papers.arxiv_2206_06735.not_isVShapedDelayGradientFlow_translate_hopfLiteralShift`,
  `Papers.arxiv_2206_06735.translate_hopfLiteralShift_notMem_moduliSpaceOne`, and
  `Papers.arxiv_2206_06735.translate_neg_hopfLiteralShift_mem_moduliSpaceOneBounded`.
- **Sharp amended theorems**: `Papers.arxiv_2206_06735.rabinowitzToDelayShift`,
  `Papers.arxiv_2206_06735.hasDerivAt_rabinowitzToDelayShift`,
  `Papers.arxiv_2206_06735.rabinowitzToDelayShift_sobolev_bridge_ae`, and
  `Papers.arxiv_2206_06735.rabinowitzToDelayLift_mem_moduliSpaceOneBounded`.

---

### 3. Section 1, Eq. (5) (`main.tex` lines 128–130): Asymptotic Denominator in the Uniform Lower Bound for $\Delta r$

- **Compiled location**: Section 1, lines 127–132, Eq. (5) of `main.tex` (`arXiv:2206.06735v1`).
- **Statement in `arXiv:2206.06735v1`**: Immediately after Lemma 1.2, which shows
  $\partial_s \tau(s) \ge -\frac{\mathcal{A}_1(v_-) - \mathcal{A}_1(v_+)}{1 - \mathcal{A}_1(v_+)}
  > -1$, Eq. (5) writes the identical right-hand side for the radial Laplacian:
  $$\Delta r \ge -\frac{\mathcal{A}_1(v_-) - \mathcal{A}_1(v_+)}{1 - \mathcal{A}_1(v_+)} > -1.$$
- **Mathematical analysis**: Along any solution $w = (r, x)$ of Eq. (4) for an SFT-like family
  $J_t$, the first-order component equations $\partial_s r = \alpha(\partial_t x) - \tau(s)$ and
  $\partial_t r = -\alpha(\partial_s x)$ combine via $d(x^*\alpha) = x^*(d\alpha)$ to give the
  exact identity
  $$\Delta r(s, t) + \partial_s \tau(s) = d\alpha_{x(s, t)}\!\left((\partial_s x)^\xi,
  J_{t,\xi}((\partial_s x)^\xi)\right) \ge 0,$$
  so $\Delta r(s, t) \ge -\partial_s \tau(s)$ (with a minus sign on $\partial_s \tau$). Bounding
  $\Delta r$ from below therefore uses an upper bound on $\partial_s \tau(s)$ rather than the lower
  bound of Lemma 1.2. From $\partial_s T + T = 1 - \mathcal{A}_1(w_s) \ge 1 - \mathcal{A}_1(v_-)$
  one obtains $e^{\tau(s)} \ge 1 - \mathcal{A}_1(v_-) > 0$ and
  $$\partial_s \tau(s) = \frac{1 - \mathcal{A}_1(w_s)}{e^{\tau(s)}} - 1 \le
  \frac{1 - \mathcal{A}_1(v_+)}{1 - \mathcal{A}_1(v_-)} - 1 =
  \frac{\mathcal{A}_1(v_-) - \mathcal{A}_1(v_+)}{1 - \mathcal{A}_1(v_-)},$$
  giving the uniform lower bound $\Delta r \ge -\frac{\mathcal{A}_1(v_-) - \mathcal{A}_1(v_+)}{1 -
  \mathcal{A}_1(v_-)} = 1 - e^{r_+ - r_-}$ purely in terms of the asymptotic critical points
  $v_\pm$. On the explicit heteroclinic trajectory `heteroclinicDelayCyl` on $\mathbb{R} \times S^3$
  connecting $v_- = (0, (1, 0, 0, 0))$ to the double-covered Hopf orbit $v_+ = (4\pi, \gamma_2)$,
  evaluating at $(s, t) = (1/2, 0)$ gives $\Delta r(1/2, 0) < -1 < -\frac{\mathcal{A}_1(v_-) -
  \mathcal{A}_1(v_+)}{1 - \mathcal{A}_1(v_+)}$.
- **Formalized counterexample**:
  `Papers.arxiv_2206_06735.isVShapedDelayGradientFlow_heteroclinicDelayCyl`,
  `Papers.arxiv_2206_06735.tendsto_heteroclinicDelayCyl_atBot`,
  `Papers.arxiv_2206_06735.tendsto_heteroclinicDelayCyl_atTop`,
  `Papers.arxiv_2206_06735.cylLaplacianR_heteroclinicDelayCyl_half_lt_neg_one`, and
  `Papers.arxiv_2206_06735.cylLaplacianR_heteroclinicDelayCyl_lt_delay_lower_bound`.
- **Sharp amended theorems**: `Papers.arxiv_2206_06735.one_sub_actionOne_atBot_le_exp_cylTau`,
  `Papers.arxiv_2206_06735.deriv_cylTau_le_of_isVShapedDelayGradientFlow`,
  `Papers.arxiv_2206_06735.cylLaplacianR_add_deriv_cylTau_eq`,
  `Papers.arxiv_2206_06735.cylLaplacianR_ge_neg_deriv_cylTau`,
  `Papers.arxiv_2206_06735.cylLaplacianR_ge_of_isVShapedDelayGradientFlow`, and
  `Papers.arxiv_2206_06735.cylLaplacianR_ge_one_sub_exp_sub_of_isCriticalPoint`.

## Source & Attribution

- **Title**: *V-shaped action functional with delay*
- **Author(s)**: Urs Frauenfelder
- **Copyright**: Copyright © 2023 Urs Frauenfelder (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.06735 (`arXiv:2206.06735v1`); DOI:
  https://doi.org/10.1134/s1560354723510020; *Regular and Chaotic Dynamics* (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Foundations

Every definition, construction, lemma, equation, and theorem in `main.tex`
(`arXiv:2206.06735v1`) is formalized on smooth contact manifolds $(M, \alpha)$ (`TauCeti.SmoothForm`
and `TauCeti.SmoothForm.IsContactForm`), their symplectizations $(\mathbb{R} \times M, d(e^r \alpha))$,
smooth $S^1$-families of SFT-like almost complex structures, smooth loop spaces
$\mathcal{L} = C^\infty(\mathrm{AddCircle}\,1, \mathbb{R} \times M)$, smooth cylinders
$C^\infty(\mathbb{R} \times \mathrm{AddCircle}\,1, \mathbb{R} \times M)$, and whole-line Sobolev
spaces $W^{1,2}(\mathbb{R})$ (`TauCeti.W1p (volume : Measure ℝ) ⊤ 2`):

- **Section 1 & Section 2 — Interpolating functionals, first variation, $L^2$-gradient, and
  Lemma 1.1 (Eqs. (1)–(2))**:
  - V-shaped function $h(\rho) = \rho(\ln\rho - 1) + 1$, strict monotonicity of $h' = \ln$ onto
    $\mathbb{R}$, free and normalized loop spaces $\mathcal{L}$, $\overline{\mathcal{L}}$,
    normalization projection $\Pi$, and functionals $\mathcal{A}_\theta$, $\mathcal{A}_0$,
    $\mathcal{A}_1$, $\mathcal{A}_2$, $\mathcal{A}_3$ (`Defs.lean`).
  - Loop tangent bundle $T_v \mathcal{L}$, $L^2$-metric $g_J$, and gradient vector field
    $\nabla \mathcal{A}_\theta$ (`LoopMetric.lean`, `GradientFlow.lean`).
  - Exact first variation formula Eq. (9) via Stokes' theorem for exterior derivatives on
    rectangles, variational characterization of $\nabla \mathcal{A}_\theta$ (Eq. (11)), and
    slicewise energy dissipation $\frac{d}{ds}\mathcal{A}_\theta(w_s) = -g_J(\partial_s w_s,
    \partial_s w_s) \le 0$ (`FirstVariation.lean`).
  - Construction of smooth cylinder variations realizing arbitrary initial loop velocities via the
    Riemannian exponential map, variational definition of `IsCriticalPoint`, and **Lemma 1.1**
    (`isCriticalPoint_actionTheta_iff`, `isCriticalPoint_actionTheta_iff_loopX`,
    `actionTheta_eq_of_isCriticalPoint`): critical points of $\mathcal{A}_\theta$ are independent of
    $\theta$ and consist precisely of constant-$r$ generalized $1$-periodic Reeb orbits
    $\partial_t x = r R_\alpha(x)$ with critical value $\mathcal{A}_\theta(v) = 1 - e^r < 1$
    (`CriticalPoints.lean`).
- **Section 3 — Delay parameter ODE, Lemma 1.2, and cylinder Laplacian (Eq. (5))**:
  - Continuity of loop mean, area integral, and $\mathcal{A}_1$ with respect to $C^1$ loop
    convergence (`loopTangentLift`), delay ODE $\partial_s \tau(s) = \frac{1 - \mathcal{A}_1(v_s)}{e^{\tau(s)}} - 1$
    (Eq. (14)), causal integral representation giving $e^{\tau(s)} \le 1 - \mathcal{A}_1(v_+)$
    (Eq. (16)), and **Lemma 1.2** (`deriv_cylTau_ge_of_isVShapedDelayGradientFlow`):
    $\partial_s \tau(s) \ge -\frac{\mathcal{A}_1(v_-) - \mathcal{A}_1(v_+)}{1 - \mathcal{A}_1(v_+)} > -1$
    (`DelayBound.lean`).
  - Dual lower bound $1 - \mathcal{A}_1(v_-) \le e^{\tau(s)}$, upper bound on $\partial_s \tau(s)$,
    exact cylinder Laplacian identity $\Delta r + \partial_s \tau =
    d\alpha((\partial_s x)^\xi, J_{t,\xi}((\partial_s x)^\xi)) \ge 0$, and sharp uniform lower bound
    $\Delta r \ge -\frac{\mathcal{A}_1(v_-) - \mathcal{A}_1(v_+)}{1 - \mathcal{A}_1(v_-)} =
    1 - e^{r_+ - r_-}$ (`CylinderLaplacian.lean`).
- **Section 4 — Vertical translation covariance, $W^{1,2}(\mathbb{R})$ operator inversion, and
  Theorem 1.3**:
  - Uniqueness of the Lagrange multiplier $\tau(s) = -\mathcal{A}_3(v_s)$ for normalized cylinders
    (Eq. (7)), action dissipation $\partial_s \mathcal{A}_3(v_s) = -g_J(\partial_s v_s,
    \partial_s v_s) \le 0$, and covariance of perturbed Cauchy–Riemann equations and slice energy
    under $s$-dependent vertical translations (`TranslationCovariance.lean`).
  - Causal shift $\rho_v = -\mathcal{A}_3(v) - K(g_J(\partial_s v, \partial_s v))$, its
    identification a.e. with the whole-line Sobolev isomorphism $(\partial_s + 1)^{-1} \colon
    L^2(\mathbb{R}) \stackrel{\sim}{\to} W^{1,2}(\mathbb{R})$ (`rabinowitzToDelayShift_sobolev_bridge_ae`),
    inverse lift $\mathcal{R}$, **Theorem 1.3** (`moduliSpaceOneBoundedEquivModuliSpaceThree`:
    $\mathcal{M}_1^{\mathrm{bdd}} \simeq \mathcal{M}_3$), and surjectivity of $\Pi_* \colon
    \mathcal{M}_1 \to \mathcal{M}_3$ (`ModuliBijection.lean`).
- **Concrete witnesses & statement refinements on $(S^3, \alpha_{\mathrm{std}}, J_{\mathrm{std}})$**:
  - Explicit $k$-fold Hopf Reeb critical orbits and a non-constant heteroclinic delay gradient flow
    trajectory on $\mathbb{R} \times S^3$ jointly instantiating Lemma 1.1, Lemma 1.2, and Theorem 1.3
    (`SphereThreeWitnesses.lean`), together with counterexamples for the three statement refinements
    recorded in `## Formalization Notes` (`SphereThreeCounterexamples.lean`).

*(Note: Introductory prose in Section 1 mentioning the separate preprint `arXiv:2202.00281` on the
unconstrained Rabinowitz moduli space $\mathcal{M}_2 \simeq \mathcal{M}_3$ is external context not
proved in `arXiv:2206.06735v1`; the map $\Pi_*$ from $\mathcal{A}_2$ gradient flows to
$\mathcal{A}_3$ gradient flows IS proved here in `isRabinowitzTwoGradientFlow_cylProj_of_isRabinowitzOneGradientFlow`,
and all proofs in the repository depend solely on standard Lean axioms.)*

## Module Overview

### Paper Modules (`Papers/arxiv_2206_06735/`, `namespace Papers.arxiv_2206_06735`)

| Module | Summary |
|:--- |:--- |
| `Papers/arxiv_2206_06735.lean` | Top-level umbrella re-exporting all modules for `arXiv:2206.06735v1` |
| `Papers/arxiv_2206_06735/Defs.lean` | $h(\rho)$, loop spaces $\mathcal{L}$, $\overline{\mathcal{L}}$, projection $\Pi$, and functionals $\mathcal{A}_\theta$, $\mathcal{A}_0$–$\mathcal{A}_3$ |
| `Papers/arxiv_2206_06735/LoopMetric.lean` | Loop tangent space $T_v \mathcal{L}$, $L^2$-metric $g_J$, and formal gradient $\nabla \mathcal{A}_\theta$ |
| `Papers/arxiv_2206_06735/GradientFlow.lean` | Cylinders, vertical translations, $\Pi_*$, perturbed Cauchy–Riemann equations, and moduli spaces |
| `Papers/arxiv_2206_06735/FirstVariation.lean` | First variation formula Eq. (9), $L^2$-gradient identity Eq. (11), and action dissipation |
| `Papers/arxiv_2206_06735/CriticalPoints.lean` | Smooth loop variations via `riemannianExp`, `IsCriticalPoint`, and Lemma 1.1 |
| `Papers/arxiv_2206_06735/DelayBound.lean` | $C^1$ loop convergence, delay ODE Eq. (14), bound Eq. (16), Lemma 1.2, and $\Delta r$ |
| `Papers/arxiv_2206_06735/CylinderLaplacian.lean` | Dual bound on $e^{\tau(s)}$, upper bound on $\partial_s \tau$, $\Delta r + \partial_s \tau \ge 0$, and repaired Eq. (5) |
| `Papers/arxiv_2206_06735/TranslationCovariance.lean` | $\mathcal{A}_3$ dissipation, multiplier uniqueness, and vertical translation covariance |
| `Papers/arxiv_2206_06735/ModuliBijection.lean` | Causal shift $\rho_v$, $W^{1,2}(\mathbb{R})$ Sobolev bridge, $\mathcal{R}$, and Theorem 1.3 |
| `Papers/arxiv_2206_06735/SphereThreeWitnesses.lean` | Hopf Reeb orbits and non-constant heteroclinic delay gradient flow witness on $\mathbb{R} \times S^3$ |
| `Papers/arxiv_2206_06735/SphereThreeCounterexamples.lean` | Counterexamples on $\mathbb{R} \times S^3$ for the three statement refinements in `## Formalization Notes` |

### Reusable Background Modules (`PaperLib/`)

| Module | Summary |
|:--- |:--- |
| `PaperLib/Analysis/Sobolev/RealLineOperators.lean` | Weak derivatives and operator $u \mapsto u + u'$ on $W^{1,2}(\mathbb{R})$ |
| `PaperLib/Analysis/Sobolev/CausalConvolution.lean` | Causal exponential convolution $K f(s) = \int_{-\infty}^s e^{u - s} f(u)\,du$ for bounded and $L^1$ inputs |
| `PaperLib/Analysis/Sobolev/CausalConvolutionLp.lean` | Young $L^p$ estimates for $K$ and linear equivalence $W^{1,2}(\mathbb{R}) \simeq_{\mathbb{R}} L^2(\mathbb{R})$ |
| `PaperLib/Geometry/Contact/Symplectization.lean` | Liouville vector field, extended Reeb field, and symplectic form $d(e^r \alpha)$ on $\mathbb{R} \times M$ |
| `PaperLib/Geometry/Contact/SFTAlmostComplex.lean` | SFT-like almost complex structures and smooth families on $\mathbb{R} \times M$ |
| `PaperLib/Geometry/Contact/SphereThreeSymplectization.lean` | Standard contact form and SFT-like almost complex structure on $\mathbb{R} \times S^3$ |
