# Travelling waves in a PDE--ODE coupled system with nonlinear diffusion (`arXiv:2202.07748`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Travelling waves in a PDE-ODE coupled system with nonlinear diffusion*
- **Author(s)**: Koondanibha Mitra, Jack M. Hughes, Stefanie Sonner, Hermann J. Eberl, Jack D. Dockery
- **Copyright**: Copyright © 2022 Koondanibha Mitra, Jack M. Hughes, Stefanie Sonner, Hermann J. Eberl, Jack D. Dockery (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.07748 (`arXiv:2202.07748v1`); arXiv math.AP (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, reductions, lemmas, propositions, theorems, corollaries, and analytical remarks in **Sections 1–4** of `ms.tex` (`arXiv:2202.07748`), proved strictly inside `namespace Papers.arxiv_2202_07748` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

- **Numerical and biological sections**: Sections 5–6 and Appendix A of the preprint (finite-volume / backward-Euler PDE discretizations, the RK4-bisection ODE solver in Algorithm 5.1, AUTO-07P numerical continuation runs, parameter/grid-refinement tables, and biological interpretation) contain numerical experiments and simulation algorithms rather than analytical theorems, and lie outside the formal theorem scope.
- **Source statement refinements**: Six mathematical discrepancies in the source text (together with formal counterexamples on genuine canonical instances satisfying all standing hypotheses) are documented in [Formalization Notes](#formalization-notes) and proved in [`ErrataWitnesses.lean`](Papers/arxiv_2202_07748/ErrataWitnesses.lean).

## Module Map

| Module | Contents |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2202_07748/Defs.lean) | Standing assumptions `(P1)`–`(P2)`, parameter regime `(2.13)`, auxiliary maps (`cumulRecip`, `gFunc`, `sMinusInf`, `ell`, `gIntegral`, `phiFunc`, `phiInv`, `kirchhoff`), TW predicates, `phaseRect`, `geField`, `mMap` |
| [`Reduction.lean`](Papers/arxiv_2202_07748/Reduction.lean) | Analytic properties of `(P1)`–`(P2)` and auxiliary maps, Monod formula `(2.14)`, Rankine–Hugoniot `(2.5)`, and Section 2.1 ansatz equivalence `isReducedTW_of_isPDETravellingWave` / `isPDETravellingWave_of_isReducedTW` |
| [`PhasePlane.lean`](Papers/arxiv_2202_07748/PhasePlane.lean) | Equilibria (`geField_eq_zero_iff`), `{m = 1}` barrier bounds, maximal trajectories (`phaseOrbit`, `phaseOrbitDom`), and Lemma 3.1 (`lemma_orbit_exists`) |
| [`MMap.lean`](Papers/arxiv_2202_07748/MMap.lean) | Definition 1 (`orbitMMap`, `epsMMap`), ODE `(3.10a)`–`(3.10b)`, monotonicity in `ε`, and uniform upper bound |
| [`LowerBound.lean`](Papers/arxiv_2202_07748/LowerBound.lean) | Quadrature barrier `lowerH`/`lowerHInv`/`lowerMMap`, ODE `(3.11)`, and Lemma 3.2 (`lemma_lowerBound`) |
| [`InteriorOrbit.lean`](Papers/arxiv_2202_07748/InteriorOrbit.lean) | Forward and backward trajectory classification from interior points of `phaseRect` |
| [`LimitMMap.lean`](Papers/arxiv_2202_07748/LimitMMap.lean) | Pointwise monotone limit `limitMMap`, barriers, and local ODE `(3.10)` on positivity intervals |
| [`OrbitIdentification.lean`](Papers/arxiv_2202_07748/OrbitIdentification.lean) | Upward propagation of positivity and Grönwall comparison linking `limitMMap` to `orbitMMap` |
| [`GlobalLimitODE.lean`](Papers/arxiv_2202_07748/GlobalLimitODE.lean) | Global orbit identification `limitMMap_eq_orbitMMap`, continuity on `[s_{-∞}, 1]`, and global `(3.10)` |
| [`ZetaMap.lean`](Papers/arxiv_2202_07748/ZetaMap.lean) | Mapping `zetaMap` `(3.14)`, improper integrability near `1`, exit threshold `orbitExitS`, strict monotonicity, and `ζ(1⁻) = 0` |
| [`ZetaBoundary.lean`](Papers/arxiv_2202_07748/ZetaBoundary.lean) | Near-zero `Φ` asymptotics, divergence `ζ → -∞` at `(0, s_{-∞})`, and integrability/continuity at `orbitExitS` |
| [`ConnectingOrbit.lean`](Papers/arxiv_2202_07748/ConnectingOrbit.lean) | Connecting orbit `(connectingM, connectingS)` (`theo_01`), unique nullcline crossing, and Corollary 3.3.1 (`cor_orbit`) |
| [`OrbitComparison.lean`](Papers/arxiv_2202_07748/OrbitComparison.lean) | Backward Grönwall uniqueness, near-`1` asymptotics `(3.20)`–`(3.21)`, and power-law estimate `(3.29)` |
| [`OrbitUniqueness.lean`](Papers/arxiv_2202_07748/OrbitUniqueness.lean) | Front slope blow-up (`M'(0⁻) = -∞`), Proposition 3.4 (`pros_unique`), and `isReducedTW_eq_connectingOrbit` |
| [`WaveSpeedOrder.lean`](Papers/arxiv_2202_07748/WaveSpeedOrder.lean) | Monotonicity and scaling `(3.33)` in `v`, `cor_Bounds`, and `v → 0⁺` / `v → ∞` limits |
| [`WaveSpeedContinuity.lean`](Papers/arxiv_2202_07748/WaveSpeedContinuity.lean) | Continuity of `v ↦ M_v(s)` on `(0, ∞)` and combined Theorem 3.5 (`theo_order`) |
| [`WaveSpeedAndMain.lean`](Papers/arxiv_2202_07748/WaveSpeedAndMain.lean) | Main Theorem 2.1 (`theo_main`, `theo_main_tw_unique`), uniform `M ≤ 1 - ε` bound, particle speed `eq_particle_speed`, `sharp_front_asymptotics`, Monod `s_{-∞}`, `pros_nonExistence`, and non-vacuity witness `theo_main_monod_witness` |
| [`Stability.lean`](Papers/arxiv_2202_07748/Stability.lean) | Two-dimensional linearized $L^1$-contraction `l1PerturbEnergy_contraction`, `l1PerturbEnergy_antitoneOn`, `l1PerturbEnergy_strict_decrease_of_ne_zero`, width criterion `transverseMode_stability_of_width_lt`, and non-zero witness `isLinearizedModeSol_exp_witness` |
| [`ErrataWitnesses.lean`](Papers/arxiv_2202_07748/ErrataWitnesses.lean) | Formal counterexamples on canonical parameters for all discrepancies recorded in [Formalization Notes](#formalization-notes) |

## Main Formalized Results

- **Section 2 (Reduction & Existence)**: `isReducedTW_of_isPDETravellingWave`, `isPDETravellingWave_of_isReducedTW`, `parameterRegime_monod`, `theo_main`, `theo_main_tw_unique`, `theo_main_monod_witness`.
- **Section 3 (Phase-Plane & Asymptotics)**: `lemma_orbit_exists`, `lemma_lowerBound`, `theo_01`, `cor_orbit`, `pros_unique`, `theo_order`, `cor_Bounds`, `isReducedTW_uniform_bound_lt_one`, `eq_particle_speed`, `sharp_front_asymptotics`, `pros_nonExistence`.
- **Section 4 (2D Linear Stability)**: `l1PerturbEnergy_contraction`, `l1PerturbEnergy_antitoneOn`, `l1PerturbEnergy_strict_decrease_of_ne_zero`, `transverseMode_stability_of_width_lt`, `isLinearizedModeSol_exp_witness`.

## Formalization Notes

This document records mathematical statement discrepancies identified while formalizing Sections 1–4 of K. Mitra, J. M. Hughes, S. Sonner, H. J. Eberl, and J. D. Dockery, *Travelling waves in a PDE--ODE coupled system with nonlinear diffusion* (`arXiv:2202.07748`, `ms.tex`). Each item is paired with a compiling counterexample on genuine canonical parameters satisfying all standing and regime assumptions in [`ErrataWitnesses.lean`](Papers/arxiv_2202_07748/ErrataWitnesses.lean) and a sharp formalization of the repaired statement.

### 1. Backward exit vs. asymptotic entry and global $C^1$ claim in  (`ms.tex:579–585`)

- **Compiled statement**: Lemma 3.1 asserts that for any $(M_0, S_0) \in \mathfrak{R} := [0, 1) \times [s_{-\infty}, 1]$ there exists a unique orbit $\tau \mapsto (M, S) \in (C^1(\mathbb{R}))^2$ satisfying `(3.5)`, and part `(ii)` asserts that every non-equilibrium orbit enters $\mathfrak{R}$ for $\tau < 0$ either through $\{m = 0, s \ge s_{-\infty}\}$ or through $\{s = s_{-\infty}\}$.
- **Discrepancy**:
  1. At a non-equilibrium boundary point $(0, s_0)$ with $s_0 \in (s_{-\infty}, 1)$, the vector field satisfies $\frac{\mathrm{d}M}{\mathrm{d}\tau}(0) = v\,\ell(s_0) > 0$, so any differentiable solution satisfying `(3.5)` leaves $\mathfrak{R}$ into $\{m < 0\}$ immediately for $\tau < 0$ (and `D` is only specified on $[0, 1)$).
  2. Along an interior point on the connecting heteroclinic orbit between $(0, s_{-\infty})$ and $(0, 1)$, the trajectory remains strictly in $(0, 1) \times (s_{-\infty}, 1)$ for all $\tau \in \mathbb{R}$ and approaches $(0, s_{-\infty})$ asymptotically as $\tau \to -\infty$ rather than crossing $\{m = 0, s \ge s_{-\infty}\}$ or $\{s = s_{-\infty}\}$ in finite backward time.
- **Counterexamples**: [`erratum_lemma_orbit_exists_backward_exit`](Papers/arxiv_2202_07748/ErrataWitnesses.lean) and [`erratum_lemma_orbit_exists_backward_asymptotic`](Papers/arxiv_2202_07748/ErrataWitnesses.lean).
- **Repaired formalization**: [`lemma_orbit_exists`](Papers/arxiv_2202_07748/PhasePlane.lean) formalizes the unique trajectory on its maximal domain `phaseOrbitDom` inside `phaseRect`, explicitly including both finite-time exit/entry and asymptotic convergence to $(0, 1)$ (for $\tau \to +\infty$) and $(0, s_{-\infty})$ (for $\tau \to -\infty$).

### 2. Regularity at the sharp front and $\Phi^\nu / \Phi'$ bound in  (`ms.tex:791–792, 849`)

- **Compiled statements**:
  1. Proposition 3.4 (`ms.tex:791–792`) takes $(\widetilde{M}, \widetilde{S}) \in (C^1(\mathbb{R}))^2$ solving `(2.11)` and connecting to $(0, 1)$ from $\{s < 1\}$.
  2. In the proof (`ms.tex:849`), the constant $\widetilde{C}_\nu^2 > 0$ in `(3.29)` ($\Phi(m)^\nu \le \widetilde{C}_\nu^2 \Phi'(m)$ on $(0, 1)$) is described as using $\min_{m \in (\varepsilon, 1)} \Phi(m)^\nu (\Phi'(m))^{-1} > 0$.
- **Discrepancy**:
  1. At a finite arrival coordinate $\widetilde{\xi}$, the connecting orbit satisfies $\widetilde{M}'(\xi) \to -\infty$ as $\xi \nearrow \widetilde{\xi}$, so $\widetilde{M}$ fails to be differentiable at $\widetilde{\xi}$ and $(\widetilde{M}, \widetilde{S}) \notin (C^1(\mathbb{R}))^2$.
  2. Under `(P1)` ($D(m) \sim c\,(1-m)^{-b}$ with $b > 1$), $\Phi'(m) = m D(m)$ grows faster as $m \nearrow 1$ than $\Phi(m)^\nu$ for $\nu \in (0, 1)$, so $\Phi(m)^\nu / \Phi'(m) \to 0$ as $m \nearrow 1$ and $\inf_{m \in (\varepsilon, 1)} \Phi(m)^\nu (\Phi'(m))^{-1} = 0$; inequality `(3.29)` holds using the supremum of $\Phi(m)^\nu / \Phi'(m)$ on $(\varepsilon, 1)$ rather than the minimum.
- **Counterexamples**: [`erratum_pros_unique_not_c1`](Papers/arxiv_2202_07748/ErrataWitnesses.lean) and [`erratum_pros_unique_phi_ratio_inf_zero`](Papers/arxiv_2202_07748/ErrataWitnesses.lean).
- **Repaired formalization**: [`pros_unique`](Papers/arxiv_2202_07748/OrbitUniqueness.lean) assumes `(2.11)` on the open interior positivity interval $(\xi_{\mathrm{lo}}, T)$ with $(M, S) \to (0, 1)$ at $T$ (and `isReducedTW_eq_connectingOrbit` recovers the full travelling wave with $D(M) M' \in C(\mathbb{R})$), while [`phiFunc_rpow_le_const_mul_deriv`](Papers/arxiv_2202_07748/OrbitComparison.lean) proves the upper bound `(3.29)` cleanly using the supremum near $1$.

### 3. Non-strict vs. strict monotonicity in  `(i)` (`ms.tex:928, 949`)

- **Compiled statement**: Theorem 3.5 `(i)` states for fixed $s \in [s_{-\infty}, 1)$ that $\mathfrak{M}_v(s)$ is strictly increasing with $v > 0$.
- **Discrepancy**: As established in the proof of Theorem 2.1 (`ms.tex:1023–1031`), for every $s \in [s_{-\infty}, 1)$ there exists $\hat{v} > 0$ such that $\mathfrak{M}_v(s) = 0$ for all $0 < v \le \hat{v}$. Thus $v \mapsto \mathfrak{M}_v(s)$ is constant $0$ on $(0, \hat{v}]$ and is not globally strictly increasing on $(0, \infty)$. (In the proof at `ms.tex:949`, evaluating the integral over $(s_1, 1)$ also omits the boundary term $-\Phi(\varepsilon)$ from $(1 - v_1^2 / v_2^2)(\Phi(\mathfrak{M}_{v_2}^\varepsilon(s_1)) - \Phi(\varepsilon))$.)
- **Counterexample**: [`erratum_theo_order_not_strictMono`](Papers/arxiv_2202_07748/ErrataWitnesses.lean).
- **Repaired formalization**: [`theo_order`](Papers/arxiv_2202_07748/WaveSpeedContinuity.lean) proves global monotonicity `MonotoneOn` on $(0, \infty)$ together with strict monotonicity $\mathfrak{M}_{v_1}(s) < \mathfrak{M}_{v_2}(s)$ whenever $0 < v_1 < v_2$ and $0 < \mathfrak{M}_{v_2}(s)$. In [`WaveSpeedOrder.lean`](Papers/arxiv_2202_07748/WaveSpeedOrder.lean), the integral comparison compares $\mathfrak{M}_{v_1}$ directly against $\mathfrak{M}_{v_2}^\varepsilon$, retaining $+\Phi(\varepsilon) > 0$.

### 4. Sign condition on $\mathcal{G}(s)$ in  (`ms.tex:1012–1015`)

- **Compiled statement**: Corollary 3.5.1 asserts unconditionally that for $v_0 < v$ (and $s \in [s_{-\infty}, 1]$), $(v/v_0)^2 \Phi(\mathfrak{M}_{v_0}(s)) \le \Phi(\mathfrak{M}_v(s)) \le (v/\gamma)^2 \mathcal{G}(s)$.
- **Discrepancy**: As discussed around `(2.15)` and Figure 1 (`ms.tex:418`), $\mathcal{G}(s)$ can become strictly negative on parts of $(s_{-\infty}, 1)$ even when `(P1)`–`(P2)` and `(2.13)` hold. Wherever $\mathcal{G}(s) < 0$, $(v/\gamma)^2 \mathcal{G}(s) < 0 \le \Phi(\mathfrak{M}_v(s))$, violating the upper inequality. (The lower bound also implicitly requires $0 < v_0 \le v$.)
- **Counterexample**: [`erratum_cor_Bounds_neg_gIntegral`](Papers/arxiv_2202_07748/ErrataWitnesses.lean), exhibiting the Monod system with $\kappa = 1/100$, $\lambda = 3/10$, $\gamma = 3/10$, $s = 1/10 \in (s_{-\infty}, 1)$, and $v = 1$, where `(P1)`, `(P2)`, and `(2.13)` hold while $\mathcal{G}(1/10) < 0 \le \Phi(\mathfrak{M}_1(1/10))$.
- **Repaired formalization**: [`cor_Bounds`](Papers/arxiv_2202_07748/WaveSpeedOrder.lean) proves the upper bound under `0 ≤ gIntegral f lam γ s`, and [`limitMMap_v_phi_le_max_gIntegral`](Papers/arxiv_2202_07748/WaveSpeedOrder.lean) proves the unconditional bound $\Phi(\mathfrak{M}_v(s)) \le (v/\gamma)^2 \max(\mathcal{G}(s), 0)$.

### 5. Missing $1/a$ exponent on the sharp-front prefactor (`ms.tex:1059`)

- **Compiled statement**: From $\delta M^{a-1} \frac{\mathrm{d}M}{\mathrm{d}\xi} \sim -v$ as $\xi \nearrow 0$, `ms.tex:1059` writes $M(\xi) \sim \frac{a v}{\delta} \lvert \xi \rvert^{1/a}$.
- **Discrepancy**: Integrating $M^{a-1} M' \sim -v / \delta$ yields $M(\xi)^a \sim \frac{a v}{\delta} (-\xi)$, so $M(\xi) \sim \left(\frac{a v}{\delta}\right)^{1/a} \lvert \xi \rvert^{1/a}$; the exponent $1/a$ on the prefactor $a v / \delta$ is missing whenever $a v / \delta \ne 1$.
- **Counterexample**: [`erratum_sharp_front_prefactor_typo`](Papers/arxiv_2202_07748/ErrataWitnesses.lean).
- **Repaired formalization**: [`sharp_front_asymptotics`](Papers/arxiv_2202_07748/WaveSpeedAndMain.lean) proves `M(ξ) / (-ξ)^(1 / a) → (a * v / L₀)^(1 / a)` as $\xi \nearrow 0$ together with local $(1/a)$-Hölder continuity at $\xi = 0$.

### 6. Non-strict decrease on the zero perturbation in  (`ms.tex:1183–1187`)

- **Compiled statement**: Theorem 4.1 (`ms.tex:1186`) states that if $\Lambda_n^2 > 2 f(1) - \lambda > 0$, then $t \mapsto \int_{\mathbb{R}^-} \left[\lvert M_n^{(1)}(t)\rvert + \gamma^{-1} \lvert S_n^{(1)}(t)\rvert\right]$ is strictly decreasing for $t > 0$.
- **Discrepancy**: The zero perturbation $(M_n^{(1)}, S_n^{(1)}) = (0, 0)$ satisfies all hypotheses of Theorem 4.1 (`IsLinearizedModeSol`), yet its weighted $L^1$ energy vanishes identically and is not strictly decreasing.
- **Counterexample**: [`erratum_theo_stability_zero_not_strict`](Papers/arxiv_2202_07748/ErrataWitnesses.lean).
- **Repaired formalization**: [`l1PerturbEnergy_antitoneOn`](Papers/arxiv_2202_07748/Stability.lean) establishes monotone non-increase globally on $[0, \infty)$, while [`l1PerturbEnergy_strict_decrease_of_ne_zero`](Papers/arxiv_2202_07748/Stability.lean) and [`transverseMode_stability_of_width_lt`](Papers/arxiv_2202_07748/Stability.lean) establish strict decrease between $t_1 < t_2$ whenever $M_n^{(1)}$ is not almost everywhere zero on $(t_1, t_2) \times (-\infty, 0)$; non-vacuity of strictly decaying non-zero solutions is shown in [`isLinearizedModeSol_exp_witness`](Papers/arxiv_2202_07748/Stability.lean).
