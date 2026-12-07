# Formalization of *Response Behavior of Bi-stable Point Wave Energy Absorbers under Harmonic Wave Excitations* (`arXiv:2202.00351v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement and formula discrepancies between the compiled LaTeX source (`main.tex`, `arXiv:2202.00351v1`) of:

> Mohammad A. Khasawneh and Mohammed F. Daqaq, *Response Behavior of Bi-stable Point Wave Energy Absorbers under Harmonic Wave Excitations*, `arXiv:2202.00351v1` (2022)

and the exact mathematical derivations verified in `Papers/arxiv-2202.00351/`. Each item is accompanied by a compiling intended-domain counterexample in `Papers/arxiv-2202.00351/Errata.lean` (under `namespace Papers.arxiv_2202_00351`).

---

### 1. Nondimensional Parameter Groups in Section 3.1 (Eq. (10), line 242)

- **Compiled source**: In the inline parameter list immediately following Eq. (10), the dimensionless radiation weight, wave-excitation amplitude, and normalized impulse response kernel are printed as:
  $$\delta_1 = \frac{m + m_\infty}{M}, \qquad g_{\mathrm{wave}} = \frac{A_{\mathrm{wave}} M}{R(m + m_\infty)} \Omega \sqrt{\frac{3\overline{B}}{\pi}}, \qquad \overline{h} = \frac{h}{M}\sqrt{\frac{R}{g}}.$$
- **Exact derivation**: Rescaling $Y = y/R$ and $t^* = t\sqrt{g/R}$ in the dimensional Cummins equation (Eq. (1a)), dividing through by $(m + m_\infty) g$, and substituting $B(\omega) = M \omega \overline{B}$, $M = \frac{2}{3}\pi R^3 \rho$, and $\omega = \Omega \sqrt{g/R}$ into Haskind's relation (Eq. (4)) yields:
  $$\delta_1 = \frac{M}{m + m_\infty}, \qquad g_{\mathrm{wave}} = \frac{A_{\mathrm{wave}} M}{R(m + m_\infty)} \frac{1}{\Omega} \sqrt{\frac{3\overline{B}}{\pi}}, \qquad \overline{h}(t^*) = \frac{h(t^*\sqrt{R/g})}{M}\frac{R}{g}.$$
  In particular, $\delta_1$ is inverted in the printed list, $g_{\mathrm{wave}}$ carries $\Omega$ in the numerator rather than $1/\Omega$, and $\overline{h}$ lacks one factor of $\sqrt{R/g}$ to render the convolution term dimensionless.
- **Lean formalization & counterexample**:
  - Exact Haskind identity and ODE equivalence: `haskindForceAmp_div_eq_dimlessHaskindForceAmp` and `isCumminsSol_iff_isDimlessAbsorberSol` in `Papers/arxiv-2202.00351/Model.lean`.
  - Compiling physical-parameter counterexample: `errata_nondim_counterexample` in `Papers/arxiv-2202.00351/Errata.lean`.

---

### 2. Radiation Convolution Coefficients $(\xi_k, \bar{\xi}_k)$ in Eqs. (24), (36), and (54) (lines 354–356, 426–428, 655–657)

- **Compiled source**: In Eq. (24) (lines 354–355), Eq. (36) (lines 426–427), and Eq. (54) (lines 655–656), the $4\mu^4 + \omega^4$ rational terms are printed as:
  $$\xi_{\mathrm{printed}}(\omega) = \frac{\lambda_1 \omega}{\mu^2 + \omega^2} + \frac{2\lambda_2 \mu^2 \omega}{4\mu^4 + \omega^4} - \frac{\lambda_3 \omega^3}{4\mu^4 + \omega^4}, \qquad \bar{\xi}_{\mathrm{printed}}(\omega) = \frac{\lambda_1 \mu}{\mu^2 + \omega^2} + \frac{\lambda_2(2\mu^3 - \mu\omega^2)}{4\mu^4 + \omega^4} - \frac{\lambda_3(2\mu^3 + \mu\omega^2)}{4\mu^4 + \omega^4},$$
  which transposes $(\lambda_2, \lambda_3) \mapsto (\lambda_3, -\lambda_2)$ relative to the exact integral of Eq. (20) and reverses the sign of $\bar{\xi}$. In addition, in Eq. (54) (line 655), the numerator of the $\lambda_3$ term in $\xi_2$ is printed with exponent $G_0^{2/3}$ instead of $(\sqrt{G_0})^3 = G_0^{3/2}$ (since $\omega = \sqrt{G_0}$ in the period-doubling problem).
- **Exact derivation**: Integrating $\overline{h}(T_0 - \tau) (i\omega e^{i\omega\tau})$ over $[0, T_0]$ for $\overline{h}(u) = e^{-\mu u}(\lambda_1 + \lambda_2 \cos(\mu u) + \lambda_3 \sin(\mu u))$ gives:
  $$\xi(\omega) = \frac{\lambda_1 \omega}{\mu^2 + \omega^2} + \frac{\lambda_2 \omega^3 + 2\lambda_3 \mu^2 \omega}{4\mu^4 + \omega^4}, \qquad \bar{\xi}(\omega) = \frac{\lambda_1 \mu}{\mu^2 + \omega^2} + \frac{\lambda_2(2\mu^3 + \mu\omega^2) + \lambda_3(2\mu^3 - \mu\omega^2)}{4\mu^4 + \omega^4}.$$
  At the Table 1 parameters $(\mu, \lambda_1, \lambda_2, \lambda_3) = (0.8, -0.44, 0.62, 0.24)$ and $\omega = 1$, $\bar{\xi}(1) = \frac{2642}{7741} > 0$, whereas transposing $(\lambda_2, \lambda_3) \mapsto (\lambda_3, -\lambda_2)$ gives $\bar{\xi}_{\mathrm{printed}}(1) = -\frac{2538}{7741} < 0$.
- **Lean formalization & counterexample**:
  - Exact convolution theorem and positivity: `integral_radKernel_mul_exp`, `radXi`, `radXiBar`, `radXi_sqrt`, `radXiBar_sqrt`, and `radXiBar_table1_one_pos` in `Papers/arxiv-2202.00351/RadiationIntegral.lean` and `Papers/arxiv-2202.00351/PeriodDoubling.lean`.
  - Compiling counterexample: `errata_radiation_coeff_counterexample` in `Papers/arxiv-2202.00351/Errata.lean`.

---

### 3. Second-Order Multiple-Scales Derivative Expansion in Eq. (12) (line 259)

- **Compiled source**: Line 259 prints:
  $$\ddot{(\cdot)} = D_0^2 + \epsilon^2 D_1 + 2\epsilon D_0 D_1 + 2\epsilon^2 D_0 D_2 + O(\epsilon^3).$$
- **Exact derivation**: Applying the chain rule twice along $T_n = \epsilon^n t^*$ ($n = 0, 1, 2$) yields $\epsilon^2 D_1^2$ rather than $\epsilon^2 D_1$ (and the paper uses the corrected $-D_1^2 z_0$ term in Eq. (17), line 299).
- **Lean formalization & counterexample**:
  - Exact second-order chain rule: `hasDerivAt_multiScale_second` in `Papers/arxiv-2202.00351/MultipleScales.lean`.
  - Compiling counterexample: `errata_multiScale_second_counterexample` in `Papers/arxiv-2202.00351/Errata.lean`.

---

### 4. Inter-Well Cyclic-Fold Octic Polynomial in Eq. (43) (lines 586–587)

- **Compiled source**: Setting $d\Omega / d a_o = 0$ on the steady-state inter-well frequency-response curve, Eq. (43) prints:
  $$\frac{45\gamma^4}{4096\omega_n^4} a_b^8 + \frac{9\gamma^3}{128\omega_n^2} a_b^6 + \left(\frac{99\gamma^2}{64} - \frac{3\gamma^2\Omega_b^2}{128\omega_n^2} + \frac{3\gamma^2\delta_1\xi_1}{64\omega_n}\right) a_b^4 - 3\gamma(\Omega_b^2 + \omega_n^2 - \delta_1\omega_n\xi_1) a_b^2 + (\Omega_b^2 + \omega_n^2 - \delta_1\omega_n\xi_1)^2 + (\delta_2\omega_n + \delta_1\omega_n\bar{\xi}_1)^2 = 0$$
  (with an unmatched closing brace `\} ` in the final squared term).
- **Exact derivation**: Differentiating the squared steady-state inter-well frequency-response polynomial
  $$F(u) = u\left[\left(\delta_2\omega_n + \delta_1\omega_n\bar{\xi}_1\right)^2 + \left(-\frac{\Omega_b^2 + \omega_n^2}{2} + \omega_n\delta_1\xi_1 + \frac{3\gamma}{8}u + \frac{3\gamma^2}{256\omega_n^2}u^2\right)^2\right]$$
  with respect to $u = a_b^2$ and multiplying through by $4$ gives:
  $$\frac{45\gamma^4}{16384\omega_n^4} a_b^8 + \frac{9\gamma^3}{64\omega_n^2} a_b^6 + \left(\frac{99\gamma^2}{64} - \frac{9\gamma^2\Omega_b^2}{64\omega_n^2} + \frac{9\gamma^2\delta_1\xi_1}{64\omega_n}\right) a_b^4 - 3\gamma(\Omega_b^2 + \omega_n^2 - \delta_1\omega_n\xi_1) a_b^2 + (\Omega_b^2 + \omega_n^2 - \delta_1\omega_n\xi_1)^2 + (\delta_2\omega_n + \delta_1\omega_n\bar{\xi}_1)^2 = 0.$$
  The three leading coefficients in Eq. (43) are scaled by $4$, $1/2$, and $(1/6, 1/3)$ on the $\Omega_b^2$ and $\delta_1\xi_1$ parts of the $a_b^4$ term.
- **Lean formalization & counterexample**:
  - Exact polynomial, printed polynomial, exact difference, and Jacobian determinant identity: `interCyclicFoldPolyExact`, `interCyclicFoldPolyPrinted`, `interCyclicFoldPolyExact_sub_printed`, and `det_interSteadyJacobian_eq_interCyclicFoldPolyExact` in `Papers/arxiv-2202.00351/BifurcationStability.lean`.
  - Compiling Table 2 counterexample: `errata_cyclicFold1_counterexample` in `Papers/arxiv-2202.00351/Errata.lean`.

---

### 5. Steady-State Inter-Well Voltage Prefactors and Averaged Power in Eqs. (38b) and (41) (lines 449, 464)

- **Compiled source**:
  1. In Eq. (38b) (line 449), the steady-state voltage response for inter-well oscillations is printed as:
     $$v = \frac{\omega_n^2}{\omega_n^2 + \theta^2} a_o \cos(\Omega t^* - \psi_o) - \frac{\omega_n \theta}{\omega_n^2 + \theta^2} a_o \sin(\Omega t^* - \psi_o) + O(\epsilon^2).$$
  2. In Eq. (41) (line 464), the period-averaged absorbed power is printed as:
     $$P_{\mathrm{avg}} = \delta_2\left(\frac{\Omega^2 a_o^2}{2} + \frac{9\gamma^2 \Omega^2 a_o^6}{2048 \omega_n^4}\right) + O(\epsilon^2).$$
- **Exact derivation**:
  1. For $Y(t^*) = a_o \cos(\Omega t^* - \psi_o)$ (consistent with Eq. (33b), $\Gamma_2 = (\Omega^2 + i\theta\Omega)/(\Omega^2 + \theta^2)$), the exact particular solution of $\dot{v} + \theta v = \dot{Y}$ uses the oscillation frequency $\Omega$ rather than $\omega_n$:
     $$v(t^*) = \frac{\Omega^2}{\Omega^2 + \theta^2} a_o \cos(\Omega t^* - \psi_o) - \frac{\Omega \theta}{\Omega^2 + \theta^2} a_o \sin(\Omega t^* - \psi_o).$$
  2. Evaluating $\frac{1}{T^*} \int_0^{T^*} \delta_2 \dot{Y}(t^*)^2 \, dt^*$ over $T^* = 2\pi / \Omega$ on the three-harmonic inter-well expansion Eq. (38a) yields:
     $$P_{\mathrm{avg}} = \delta_2 \Omega^2 \left(\frac{a_o^2}{2} + \frac{9\gamma^2 a_o^6}{2048\omega_n^4} + \frac{27\gamma^3 a_o^8}{32768\omega_n^6} + \frac{53\gamma^4 a_o^{10}}{1048576\omega_n^8}\right),$$
     so Eq. (41) omits the $O(\gamma^3)$ and $O(\gamma^4)$ contributions from the $\cos(3\Omega t^* - 3\psi_o)$ and $\cos(5\Omega t^* - 5\psi_o)$ harmonics already retained in Eq. (38a).
- **Lean formalization & counterexample**:
  - Exact voltage ODE solution and exact three-harmonic averaged power: `hasDerivAt_steadyVoltage` and `avgPower_interWellResponse` in `Papers/arxiv-2202.00351/RadiationIntegral.lean`.
  - Compiling counterexamples: `errata_interWellVoltage_power_counterexample` in `Papers/arxiv-2202.00351/Errata.lean`.

---

### 6. Mean Inter-Well Parametric Stiffness Constant $K_0$ in Eq. (B.6) (line 973)

- **Compiled source**: Appendix B (Eq. (B.6), line 973) prints:
  $$K_0 = -\omega_n^2 + 3\gamma\left(\frac{R_1}{2} + \frac{R_3^2}{2} + \frac{R_5^2}{2}\right).$$
- **Exact derivation**: Expanding $-\omega_n^2 + 3\gamma (R_1 \cos\theta + R_3 \cos 3\theta + R_5 \cos 5\theta)^2$ via $\cos^2(m\theta) = \frac{1}{2}(1 + \cos 2m\theta)$ produces the quadratic constant term $R_1^2 / 2$:
  $$K_0 = -\omega_n^2 + 3\gamma\left(\frac{R_1^2}{2} + \frac{R_3^2}{2} + \frac{R_5^2}{2}\right).$$
- **Lean formalization & counterexample**:
  - Exact Fourier expansion and definition: `sbCoeffK0` and `interWellVariationalCoeff_eq_fourier` in `Papers/arxiv-2202.00351/SymmetryBreaking.lean`.
  - Compiling counterexample: `errata_sbCoeffK0_counterexample` in `Papers/arxiv-2202.00351/Errata.lean`.

## Source & Attribution

- **Title**: *Response Behavior of Bi-stable Point Wave Energy Absorbers under Harmonic Wave Excitations*
- **Author(s)**: Mohammad A. Khasawneh, Mohammed F. Daqaq
- **Copyright**: Copyright © 2022 Mohammad A. Khasawneh, Mohammed F. Daqaq (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.00351 (`arXiv:2202.00351v1`); arXiv math.DS (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Scope

This directory contains a Lean 4 formalization of the analytical model, perturbation derivations, stability and bifurcation analysis, effective bandwidth characterization, and Eigensystem Realization Algorithm (ERA) state-space formulation from `main.tex` (`arXiv:2202.00351v1`).

- **Axiom footprint**: Every theorem in `Papers/arxiv-2202.00351/` is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.
- **Scope**: All analytical equations, perturbation expansions, steady-state frequency-response curves, Jacobian cyclic-fold loci (`Cf₁`, `Cf₂`, `Cf₃`), cusp threshold, period-doubling Mathieu–Hill stability analysis, `5 × 5` state-space Floquet monodromy and `λ = 1` symmetry-breaking analysis, potential-shape comparisons, and Appendix A–B derivations are formalized. Figures showing numerical time-integration trajectories, FFT spectra, and stroboscopic basins of attraction are empirical simulation plots and lie outside the formal theorem scope.
- **Formalization notes**: Six typographical/algebraic discrepancies in the compiled preprint are documented with exact repairs and compiling counterexamples in `## Formalization Notes` and [`Errata.lean`](Papers/arxiv_2202_00351/Errata.lean).

---

## Module Map

All declarations live in `namespace Papers.arxiv_2202_00351` and are re-exported by [`Papers/arxiv-2202.00351.lean`](Papers/arxiv_2202_00351/):

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| [`ERA.lean`](Papers/arxiv_2202_00351/ERA.lean) | Appendix A | Discrete-time SISO LTI unit-pulse response, generalized block Hankel matrices, observability/controllability factorization, truncated-SVD balanced realization, and Gramian equivalence. |
| [`Model.lean`](Papers/arxiv_2202_00351/Model.lean) | Sections 2, 3.1, 5.1 | Governing Cummins + RL circuit ODEs, Ogilvie radiation kernel and Riemann convergence, Haskind wave-excitation relation, exact `3 × 3` ERA state-space kernel and Table 1 comparison, nondimensionalization, intra-well coordinate shift, and bi-stable potential geometry. |
| [`RadiationIntegral.lean`](Papers/arxiv_2202_00351/RadiationIntegral.lean) | Section 3 | Exact radiation convolution integral against harmonic velocity, exponential decay of initial boundary transients, steady-state voltage ODE, period-averaged absorbed power, and capture width ratio (`CWR`). |
| [`MultipleScales.lean`](Papers/arxiv_2202_00351/MultipleScales.lean) | Sections 3.1–3.3 | Multiple-scales time-derivative operators (`D₀`, `D₁`, `D₂`), intra-well and inter-well perturbation expansions, polar slow-flow modulation equations, and steady-state frequency-response curves. |
| [`BifurcationStability.lean`](Papers/arxiv_2202_00351/BifurcationStability.lean) | Sections 4, 4.1–4.2, 5.1 | Steady-state Jacobian stability, cyclic-fold bifurcation loci (`Cf₁`, `Cf₂`, `Cf₃`), intra-well cusp threshold, effective bandwidth, and potential-shape comparisons (`γ = 30, 50, 90`). |
| [`PeriodDoubling.lean`](Papers/arxiv_2202_00351/PeriodDoubling.lean) | Section 4.3, Appendix B | Intra-well period-doubling Mathieu–Hill variational linearization, secular elimination, rotating-frame Jacobian, instability tongue, and parametric constants `G₀..G₄`. |
| [`SymmetryBreaking.lean`](Papers/arxiv_2202_00351/SymmetryBreaking.lean) | Section 4.4, Appendix B | Inter-well five-harmonic variational Hill equation, `(2 + n) × (2 + n)` and `5 × 5` state-space Floquet monodromy matrices, Liouville volume contraction, `λ = 1` symmetry-breaking criterion, and parametric constants `K₀..K₁₀`. |
| [`Errata.lean`](Papers/arxiv_2202_00351/Errata.lean) | Sections 3.1–3.3, 4.1, 4.3, Appendix B | Compiling intended-domain counterexamples for all six compiled-TeX discrepancies listed in `## Formalization Notes`. |
