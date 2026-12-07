# Formalization of `arXiv:2202.00327v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

*On a hybrid continuum-kinetic model for complex fluids*, A. Chertock, P. Degond, G. Dimarco, M. Lukáčová-Medviďová, and A. Ruhi (`Hybrid_complex_fluids_submitted.tex`).

## Formalization Notes

Source file: `Hybrid_complex_fluids_submitted.tex` (*On a hybrid continuum-kinetic model for complex fluids*, A. Chertock, P. Degond, G. Dimarco, M. Lukáčová-Medviďová, and A. Ruhi).

Below we document the mathematical clarifications, domain side-conditions, and minor typographic notes encountered while formalizing Sections 2–4 in `Papers/arxiv_2202_00327/`.

---

### 1. Vacuum Degeneracy in Linear Stability (`ρ₀ = 0`, Section 3, lines 695 & 712)

1. **Location**: `Hybrid_complex_fluids_submitted.tex`, Section 3, line 695 ($(\rho_0, \bm{u}_0) \in [0,\infty) \times \mathbb{R}^d$) and line 712 ($\frac{T}{\rho_0}$ in (3.3)).
2. **Mathematical issue & counterexample**: Line 695 includes vacuum $\rho_0 = 0$ in the stability domain $[0, \infty) \times \mathbb{R}^d$, whereas line 712 divides by $\rho_0$ to form (3.3) and at $\rho_0 = 0$ the linearized `HM2` system (3.1) reduces identically to $0 = 0$ on velocity perturbations whenever $\rho_1 \equiv 0$. Consequently, for $\rho_0 = 0$, the plane wave $\bar\rho_1 = 0$, $\bar{\bm{u}}_1 = \bm{e}_0$, $\omega = i$ (with $\mathrm{Im}(\omega) = 1 > 0$) is a nontrivial exponentially growing solution of (3.1) for every $\bm{u}_0, \bm{k} \in \mathbb{R}^3$.
3. **Lean 4 counterexample**: `Papers.arxiv_2202_00327.erratum_rho0_zero_unstable` in `Papers/arxiv_2202_00327/LinearStability.lean`.
4. **Amended theorem**: `Papers.arxiv_2202_00327.trueFourier_global_stability_iff` and `Papers.arxiv_2202_00327.trueComplexHM2_global_stability_iff` in `Papers/arxiv_2202_00327/LinearStability.lean` (requiring `ρ₀ ≠ 0`, or `0 < ρ₀` for physical positive density).

---

### 2. Longitudinal Coefficient in Eq. (3.3) (`4` vs. `5`, Section 3, line 713)

1. **Location**: `Hybrid_complex_fluids_submitted.tex`, Section 3, lines 703–715 (Eq. (3.3), Eq. (3.6), and lines 806–820).
2. **Mathematical issue & counterexample**: Substituting the plane wave (3.2) into (3.1) (lines 667–670) gives viscous Fourier symbol
   $$-\tau T \Big( 2 \rho_0 |\bm{k}|^2 \bm{u} + 2 \rho_0 (\bm{k}\cdot\bm{u})\bm{k} + \big(\rho_0(\bm{k}\cdot\bm{u}) + (\bm{k}\cdot\bm{u}_0)\rho\big)\bm{k} \Big)
   = -\tau T \Big( 2 \rho_0 |\bm{k}|^2 \bm{u} + 3 \rho_0 (\bm{k}\cdot\bm{u})\bm{k} + (\bm{k}\cdot\bm{u}_0)\rho\bm{k} \Big).$$
   Dividing by $-i\rho_0$ yields $-i \tau T \big(2 |\bm{k}|^2 \bm{u} + 3 (\bm{k}\cdot\bm{u})\bm{k}\big)$, with longitudinal viscous coefficient $2 + 3 = 5$ in the characteristic polynomial $X^2 - 5 i \tau T k^2 X - T k^2(1 - i \tau \bm{k}\cdot\bm{u}_0) = 0$ and true stability threshold $|\bm{u}_0|^2 \le 25 T$. Line 713 instead prints $-2 i \tau T \big(|\bm{k}|^2 \bm{u} + (\bm{k}\cdot\bm{u})\bm{k}\big)$ (omitting $\rho_0(\bm{k}\cdot\bm{u})\bm{k}$ from the trace term when dividing by $\rho_0$), producing $2 + 2 = 4$ in (3.6) and threshold $16 T$. Specifically, for $\tau = 2/5$, $T = 1$, $\rho_0 = 1$, $\bm{u}_0 = \bm{0}$, $\bm{k} = \bm{e}_0$, $\omega = -i$, $\bar\rho = 1$, $\bar{\bm{u}} = -i \bm{e}_0$, the true Fourierized `HM2` system holds identically while (3.3) fails; and at $|\bm{u}_0| = 9/2$, $T = 1$, the true `HM2` PDE is globally stable ($81/4 < 25$) while the printed $16 T$ system has an unstable mode.
3. **Lean 4 counterexample**: `Papers.arxiv_2202_00327.erratum_paperPerturbed_ne_trueFourier` and `Papers.arxiv_2202_00327.witness_3d_subsonic_vs_paper_instability` in `Papers/arxiv_2202_00327/LinearStability.lean`.
4. **Amended theorem**: `Papers.arxiv_2202_00327.isComplexLinearizedHM2Solution_fourierMode_iff`, `Papers.arxiv_2202_00327.isTrueFourierHM2System_iff_perturbed`, `Papers.arxiv_2202_00327.trueFourier_global_stability_iff` (`‖u₀‖^2 ≤ 25 * T`), and `Papers.arxiv_2202_00327.trueFourier_directional_stability_iff` in `Papers/arxiv_2202_00327/LinearStability.lean` (alongside full analysis of the printed $16 T$ system via `Papers.arxiv_2202_00327.paperPerturbed_global_stability_iff` and `Papers.arxiv_2202_00327.paperPerturbed_angle_threshold_iff`).

---

### 3. Omitted Transverse Shear Mode in Eq. (3.4) (Section 3, lines 729–731)

1. **Location**: `Hybrid_complex_fluids_submitted.tex`, Section 3, lines 725–731 (Eq. (3.4)).
2. **Mathematical clarification**: From $(-\omega + \bm{k}\cdot\bm{u}_0 - 2 i \tau T |\bm{k}|^2)\mathtt{P}_{\bm{k}^\perp}\bm{u} = \bm{0}$ (Eq. (3.4)), lines 729–731 state that the scalar factor cannot vanish because taking its imaginary part would force $\bm{k} = \bm{0}$. Because $\omega \in \mathbb{C}$ (line 691), its imaginary part is $-\mathrm{Im}(\omega) - 2 \tau T |\bm{k}|^2$, which vanishes at the damped transverse shear dispersion branch $\omega = \bm{k}\cdot\bm{u}_0 - 2 i \tau T |\bm{k}|^2$ ($\mathrm{Im}(\omega) = -2 \tau T |\bm{k}|^2 \le 0$). In $d = 3$, $\bm{k} = \bm{e}_0 \ne \bm{0}$, $\bar\rho = 0$, $\bar{\bm{u}} = \bm{e}_1$ satisfies both the true and printed systems with $\mathtt{P}_{\bm{k}^\perp}\bar{\bm{u}} = \bm{e}_1 \ne \bm{0}$.
3. **Lean 4 witness**: `Papers.arxiv_2202_00327.erratum_line730_shear_mode` in `Papers/arxiv_2202_00327/LinearStability.lean`.
4. **Amended theorem**: `Papers.arxiv_2202_00327.trueFourier_nontrivial_iff` and `Papers.arxiv_2202_00327.paperPerturbed_nontrivial_iff` in `Papers/arxiv_2202_00327/LinearStability.lean` (classifying nontrivial modes for $\bm{k} \ne \bm{0}$ into the damped transverse shear branch and the longitudinal characteristic branch, and showing the shear branch automatically satisfies $\mathrm{Im}(\omega) = -2 \tau T \|\bm{k}\|^2 < 0$ for $\tau, T > 0$).

---

### 4. Real vs. Complex Longitudinal Amplitude in Eq. (3.5) (Section 3, line 735)

1. **Location**: `Hybrid_complex_fluids_submitted.tex`, Section 3, lines 732–735 (Eq. (3.5)).
2. **Notational note**: Line 735 writes $v \in \mathbb{R}$ for the longitudinal velocity amplitude in $\bm{u} = v \frac{\bm{k}}{|\bm{k}|}$, whereas complex Fourier eigenvectors $\bm{u} \in \mathbb{C}^d$ require $v \in \mathbb{C}$ (for example, in the longitudinal mode $\bm{k} = \bm{e}_0$, $\bar\rho = 1$, $\bar{\bm{u}} = -i \bm{e}_0$, $\omega = -i$, $v = -i \in \mathbb{C} \setminus \mathbb{R}$).
3. **Lean 4 witness**: `Papers.arxiv_2202_00327.erratum_line735_real_scalar` in `Papers/arxiv_2202_00327/LinearStability.lean`.
4. **Formalized characterization**: `Papers.arxiv_2202_00327.projKPerp_eq_zero_iff` in `Papers/arxiv_2202_00327/LinearStability.lean` ($\mathtt{P}_{\bm{k}^\perp}\bm{u} = \bm{0} \iff \exists v \in \mathbb{C},\, \bm{u} = v \frac{\bm{k}}{\|\bm{k}\|}$ for $\bm{k} \ne \bm{0}$).

---

### 5. Typographic Inequality Reversal `u₀² ≥ 16 T` (Section 3, line 818)

1. **Location**: `Hybrid_complex_fluids_submitted.tex`, Section 3, line 818.
2. **Typographic note**: After deriving $\Delta_4 = \tau^2 T^2 k^6 (16 T - u_0^2 \cos^2 \theta)$ on line 816, line 818 prints *"if $u_0^2 \geq 16 T$, then, $\Delta_4 \geq 0$, i.e. the model is stable for all values of $\theta$"*, which is a typographic reversal of $u_0^2 \le 16 T$ (the next sentence on line 819 correctly states *"On the other hand, if $u_0^2 > 16 T$, ... unstable"*).
3. **Lean 4 check**: `Papers.arxiv_2202_00327.erratum_line818_reversed_ineq` in `Papers/arxiv_2202_00327/LinearStability.lean`.
4. **Formalized characterization**: `Papers.arxiv_2202_00327.paperPerturbed_global_stability_iff` (`‖u₀‖^2 ≤ 16 * T` for `IsPaperPerturbedHM2System`) and `Papers.arxiv_2202_00327.trueFourier_global_stability_iff` (`‖u₀‖^2 ≤ 25 * T` for `IsTrueFourierHM2System`) in `Papers/arxiv_2202_00327/LinearStability.lean`.

---

### 6. Isothermal Sound Speed `c = T` vs. `c = √T` (Section 3, line 825)

1. **Location**: `Hybrid_complex_fluids_submitted.tex`, Section 3, lines 825–826.
2. **Notational note**: With $R T$ redefined as $T$ (line 697), the isothermal equation of state is $p(\rho) = T \rho$, whose acoustic sound speed is $c = \sqrt{p'(\rho_0)} = \sqrt{T}$ (so $u_0^2 > 16 T \iff M = u_0 / \sqrt{T} > 4$). Line 825 writes *"the sound speed corresponds to $c = T$"*, omitting the square root.
3. **Lean 4 theorem**: `Papers.arxiv_2202_00327.erratum_line825_sound_speed` (connecting `idealGasPressure` to `CompressibleEuler.isenPressure` and `CompressibleEuler.isenSoundSpeed T 1 ρ₀ = Real.sqrt T`) in `Papers/arxiv_2202_00327/LinearStability.lean`.

---

### 7. Omitted Density Factor in Continuous & Discrete Momentum Moments (Section 4.1, lines 851 & 932)

1. **Location**: `Hybrid_complex_fluids_submitted.tex`, Section 4.1, line 851 ($\bm{u} = \int_{\mathbb{R}^d} \bm{v} f\, d\bm{v}$) and line 932 (Eq. (4.5), $(\rho^{(i)}(\bm{x}), \bm{u}^{(i)}(\bm{x})) = \sum_{\bm{k}} (1, \bm{v}_{\bm{k}}) F^{(i)}_{\bm{k}}(\bm{x})\, \Delta\bm{v}$).
2. **Notational note**: Integrating a kinetic distribution $f$ (or discrete stage $F^{(i)}_{\bm{k}}$) against $\bm{v}$ produces the momentum density $\rho \bm{u}$ rather than the velocity $\bm{u}$ (matching $\bm{u}$ only when $\rho = 1$).
3. **Lean 4 checks**: `Papers.arxiv_2202_00327.not_isLiteralLine851Moments_of_maxwellian` and `Papers.arxiv_2202_00327.erratum_line851_counterexample` in `Papers/arxiv_2202_00327/BGKDiscretization.lean`; `Papers.arxiv_2202_00327.erratum_line932_counterexample` in `Papers/arxiv_2202_00327/BGKIMEXScheme.lean`.
4. **Formalized theorems**: `Papers.arxiv_2202_00327.integral_smul_bgkMaxwellian` and `Papers.arxiv_2202_00327.IsBGKSolution` in `Papers/arxiv_2202_00327/BGKDiscretization.lean`; `Papers.arxiv_2202_00327.dvm_imex_moment_decoupling` and `Papers.arxiv_2202_00327.dvm_ars222_explicit_stage_solution` in `Papers/arxiv_2202_00327/BGKIMEXScheme.lean`.

---

### 8. Perturbed Couette Top-Wall Boundary Condition Typo (Section 4.4, line 1147)

1. **Location**: `Hybrid_complex_fluids_submitted.tex`, Section 4.4, line 1147 ($u_y(x, 2, t) = 1 + 0.25 \sin(8\pi x)$).
2. **Typographic note**: Line 1137 specifies no-slip walls in $y$ with normal velocity $u_y = 0$, line 1142 sets initial data $\bm{u}(x, y, 0) = \big(y(1 + 0.125 \sin(8\pi x)),\, 0\big)$ (so at the top wall $y = 2$, $u_x(x, 2, 0) = 2 + 0.25 \sin(8\pi x)$ and $u_y(x, 2, 0) = 0$), and line 1145 states *"an oscillatory velocity in the $x$-direction"*, whereas line 1147 prints $u_y(x, 2, t) = 1 + 0.25 \sin(8\pi x)$ (writing $u_y$ instead of $u_x$ and $1$ instead of $2$).
3. **Lean 4 check**: `Papers.arxiv_2202_00327.erratum_line1147_couette_wall_bc` in `Papers/arxiv_2202_00327/HMMFiniteVolume.lean`.
4. **Formalized boundary values**: `Papers.arxiv_2202_00327.couetteInitVelocity_top_normal` and `Papers.arxiv_2202_00327.couetteInitVelocity_top_tangential_zero` in `Papers/arxiv_2202_00327/HMMFiniteVolume.lean`.

---

### Minor Typographic Notes in Intermediate Displays (Non-Theorem Prose)

- **Line 460 (`\tilde A_2` intermediate step)**: Prints $\frac{\tilde u_m}{R T}$ in front of the vanishing third-order centered Gaussian moment instead of $\frac{\tilde u_\ell}{R T}$ when splitting $v_\ell = (v_\ell - \tilde u_\ell) + \tilde u_\ell$; because the third centered Gaussian moment vanishes identically, the final formula on lines 462–463 is unaffected (`Papers.arxiv_2202_00327.ceMomentTildeA2_eq` in `MaxwellianMoments.lean`).
- **Lines 534–535 (Eq. (2.17))**: Omits the binary `+` sign across the line break between $\varepsilon \hat\tau R T \tilde\rho(\cdots)$ and $\varepsilon \hat\tau \alpha \{\cdots\}$; restored in `Papers.arxiv_2202_00327.ceHMMIntegrand` (`ChapmanEnskogCellProblem.lean`).
- **Line 555 (Eq. (2.18) lead-in)**: Prints $\rho(\bm{y}, t), \bm{u}(\bm{y}, t)$ in prose immediately before displaying $\tilde\rho(\bm{x}, \bm{y}, t)$ and $\tilde{\bm{u}}(\bm{x}, \bm{y}, t)$ in (2.18) (`ChapmanEnskogHomogenization.lean`).
- **Line 797 (Eq. (3.7) Sylvester matrix)**: Prints $b_2$ twice in the bottom row ($b_0, b_1, b_2, b_2, \dots, b_n$ instead of $b_3$); formalized via exact `Fin (2 * k)` Sylvester indices in `Polynomial.bilharzMatrix` (`PaperLib/Analysis/ODE/ComplexRouthHurwitz.lean`).
- **Lines 1018–1024 & lines 1031–1032 (Eq. (4.11))**: Lines 1018–1024 omit the factor $\tau_{\mathrm{HMM}}$ present in (4.7) (line 964) and write $(\rho u, \rho v)$ for $(\rho u_x, \rho u_y)$ (restored in `Papers.arxiv_2202_00327.hmmUpdate2D`); lines 1031–1032 repeat the two face-endpoint corners twice inside $\frac{1}{4}(\cdots)$, which equals the 2-corner average (`Papers.arxiv_2202_00327.faceVelGradX2D_eq_half_sum` in `HMMFiniteVolume.lean`).

## Source & Attribution

- **Title**: *On a hybrid continuum-kinetic model for complex fluids*
- **Author(s)**: A. Chertock, P. Degond, G. Dimarco, M. Lukáčová-Medviďová, A. Ruhi
- **Copyright**: Copyright © 2022 A. Chertock, P. Degond, G. Dimarco, M. Lukáčová-Medviďová, A. Ruhi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.00327v1 (`arXiv:2202.00327v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Module Map

### Layer 3 (`PaperLib/`)

- `PaperLib/Analysis/ODE/ComplexRouthHurwitz.lean`:
  General complex Bilharz–Frank–Routh–Hurwitz criterion (Eq. (3.7)) for complex polynomials $(a_0 + i b_0)\mu^n + \dots + (a_n + i b_n) = 0$ of arbitrary degree $n \ge 1$ (`Polynomial.forall_re_I_mul_neg_of_complexPoly_iff`), equivalence with Hurwitz left-half-plane stability under $z = i\mu$, quadratic specializations, Hopf boundary root theorem, and sharpness witnesses (under standard Lean axioms) for degrees $1, 2, 3$.

### Layer 4 (`Papers/arxiv_2202_00327/`, exported via `Papers/arxiv_2202_00327.lean`)

1. **`MaxwellianMoments.lean`** (Sec. 2.1–2.2):
   $d$-dimensional `maxwellian` bridged to `TauCeti.Probability.multivariateGaussian`, leading stress `leadingStressTensor` (Eqs. (2.11a), (2.11b)), dominated parametric differentiation under the velocity integral, Chapman–Enskog moments `ceMomentTildeA1`–`ceMomentTildeA4`, first-order stress `firstOrderStressTensor` (Eqs. (2.15), (2.16)), and $d = 2$ witnesses.
2. **`ContinuumModels.lean`** (Sec. 2.1, 2.3, 4.2, 4.2.1):
   Compressible Cauchy fluid system (Eq. (2.1)), Euler, Newton rheological rule Navier–Stokes, isentropic Navier–Stokes (Eq. (4.12)), hybrid multiscale `HM2` continuum PDE (Eq. (2.20)) in conservative and velocity forms, 2D conservative vector systems (Eqs. (4.6)–(4.8)), Euler limits, and nonlinear Kolmogorov shear & acceleration witnesses.
3. **`ContinuumLinearization.lean`** (Sec. 3):
   Linearized `HM2` system (Eq. (3.1)), exact Gateaux derivative characterization (`hasDerivAt_hm2Residual_zero_iff_isLinearizedHM2Solution`), and 2D damped wave witness.
4. **`ChapmanEnskogCellProblem.lean`** (Sec. 2.1–2.2):
   Unit cell $[-1, 1]^d$, $(2\mathbb{Z})^d$-periodicity, multiscale BGK cell problems (Eqs. (2.2)–(2.6)), Irving–Kirkwood stress (Eq. (2.7)), polynomial and asymptotic Chapman–Enskog expansions (Eqs. (2.8)–(2.9)), truncated homogenized stress (Eq. (2.17)), and unit-cell coordinate moments.
5. **`ChapmanEnskogHomogenization.lean`** (Sec. 2.3):
   Second-order spatial Taylor jets (Eq. (2.18)) with uniform $O(|\alpha|^3)$ Fréchet remainder (`taylor2_remainder_cubic_bound`), quadratic leading stress (Eq. (2.19)), odd-in-$\bm{y}$ antisymmetry cancellations for $\mathcal{T}^{(1,1)}$ and $\mathcal{T}^{(1,2)}$, $\varepsilon = \sqrt{\alpha}$ closure to `HM2` (`ceClosedStress_eq_hm2_add_remainder`, `tendsto_ceClosedStress_sub_hm2Stress_div_rpow`), inviscid Euler limit (`tendsto_ceClosedStress_euler`), and $d = 2$ $C^\infty$ witness.
6. **`LinearStability.lean`** (Sec. 3):
   Complexified `Linearized_HM2` ↔ real/imaginary `IsLinearizedHM2Solution`, Fourier plane-wave equivalence (Eq. (3.2)), true ($25 T$) vs. printed ($16 T$) Fourierized systems (Eq. (3.3)), orthogonal projection $\mathtt{P}_{\bm{k}^\perp}$ (Eqs. (3.4), (3.5)), Bilharz (3.7) global/directional/Hopf/instability theorems, 6 compiling Lean counterexamples, and 3D subsonic/Hopf/hypersonic witnesses.
7. **`BGKDiscretization.lean`** (Sec. 4.1):
   $R = T = 1$ continuous BGK equation (Eq. (4.1)), collision mass/momentum conservation, Cartesian discrete velocity grid $\mathcal{V}$, discrete ordinate BGK system (Eq. (4.2)), and line-851 counterexample.
8. **`BGKIMEXScheme.lean`** (Sec. 4.1):
   `ARS(2,2,2)` double Butcher tableau identification (`ars222Tableau_matches_paper`), IMEX-RK formulation (Eqs. (4.3), (4.4)), macroscopic moment decoupling (Eq. (4.5)), unique explicit stage solvability (`dvm_ars222_explicit_stage_solution`), and line-932 counterexample.
9. **`BGKWenoAP.lean`** (Sec. 4.1):
   Asymptotic-preserving $\tau \to 0^+$ limit of `ARS(2,2,2)` (`dvm_ars222_ap_stiffly_accurate_limit`), third-order Lax–Friedrichs WENO3 spatial advection operator (`dvmWeno3AdvOp`), coupled WENO3 + `ARS(2,2,2)` AP limit (`dvm_ars222_weno3_ap_limit`), and $2 \times 2$ DVM witness.
10. **`HMMFiniteVolume.lean`** (Sec. 4.2–4.5):
    2D uniform grid, Rusanov numerical fluxes (Eqs. (4.9)–(4.10)) bridged to `PaperLib.NumericalAnalysis.FiniteVolume`, discrete corner & trapezoidal face velocity gradients (Eq. (4.11)) with quadratic/bilinear exactness, discrete `HMM` and `NS` updates with periodic mass/momentum conservation, WENO3 flux coupling, and `oscill` / `Couette` (with line-1147 boundary condition note) / `Vortex` benchmark setups.

See `## Formalization Notes` for full details of clarifications and compiling Lean counterexamples.
