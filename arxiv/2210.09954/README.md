# Decomposition and Conformal Mapping Techniques for the Quadrature of Nearly Singular Integrals

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the analytical theorems, interval decompositions, conformal mappings, benchmark integrands, and Stokes single-layer potential geometry from William Mitchell, Abbie Natkin, Paige Robertson, Marika Sullivan, Xuechen Yu, and Chenxin Zhu, *Decomposition and conformal mapping techniques for the quadrature of nearly singular integrals* (`arXiv:2210.09954`, DOI: `10.1007/s10543-023-00984-w`).

## Formalization Notes

The following four formula discrepancies were identified in `template.tex` (`arXiv:2210.09954`) during formalization. Each discrepancy has a compiling counterexample and an amended formulation in `Papers/arxiv_2210_09954/`.

### 1. Derivative Formula for the Jacobi Amplitude Map (`template.tex`, Section 3.2.1, Eq. (11), line 244)

- **Compiled statement**: For the Jacobi amplitude transformation
  $$x(t) = -\pi + 2\,\mathrm{am}\!\left(\frac{\pi + t}{\pi} K(m),\, m\right), \qquad m = \frac{4}{4 + B^2}$$
  (Eq. (9), line 235), Eq. (11) (line 244) prints the derivative formula
  $$x'(t) = \frac{2}{\pi} K\!\left(\frac{4}{4 + p_y^2}\right) \mathrm{dn}\!\left(K\!\left(\frac{4}{4 + p_y^2}\right)(t - 1),\, \frac{4}{4 + p_y^2}\right),$$
  using $p_y$ in place of $B$ and writing $K(m)(t - 1)$ instead of $\frac{\pi + t}{\pi} K(m) = K(m)\left(1 + \frac{t}{\pi}\right)$ (omitting the $1/\pi$ scaling of $t$ and reversing the sign).
- **Counterexample and formalization**: Differentiating Eq. (9) via $\frac{d}{du}\mathrm{am}(u, m) = \mathrm{dn}(u, m)$ gives
  $$x'(t) = \frac{2}{\pi} K(m)\,\mathrm{dn}\!\left(\frac{\pi + t}{\pi} K(m),\, m\right)$$
  (`Papers.arxiv_2210_09954.jamMapDeriv`, `hasDerivAt_jamMap` in [`Periodic.lean`](Papers/arxiv_2210_09954/Periodic.lean)). At $B = p_y = 1$ and $t = \pi$, the printed formula `jamMapDerivPaper 1 Real.pi` differs strictly from `jamMapDeriv 1 Real.pi` (`Papers.arxiv_2210_09954.erratum1_jamDeriv_counterexample`).

### 2. Denominator in the Right-Hand Bernstein Ellipse Equation (`template.tex`, Section 4.1, Eq. (21), line 302)

- **Compiled statement**: Matching the Bernstein ellipses of common semimajor axis $a > 1$ passing through the rescaled singularities $t^* = (2A - \delta + 1 + 2Bi)/(1 + \delta)$ on $[-1, \delta]$ and $w^* = (2A - \delta - 1 + 2Bi)/(1 - \delta)$ on $[\delta, 1]$, Eq. (21) (lines 301–302) writes
  $$\frac{(2A - \delta + 1)^2}{a^2(\delta + 1)^2} + \frac{(2B)^2}{(a^2 - 1)(\delta + 1)^2} = 1 = \frac{(2A - \delta - 1)^2}{a^2(\delta + 1)^2} + \frac{(2B)^2}{(a^2 - 1)(1 - \delta)^2},$$
  printing $a^2(\delta + 1)^2$ instead of $a^2(1 - \delta)^2$ in the denominator of the first term on the right-hand side.
- **Counterexample and formalization**: Because $\mathrm{Re}(w^*) = (2A - \delta - 1)/(1 - \delta)$, the right-hand ellipse equation is
  $$\frac{(2A - \delta - 1)^2}{a^2(1 - \delta)^2} + \frac{(2B)^2}{(a^2 - 1)(1 - \delta)^2} = 1$$
  (`Papers.arxiv_2210_09954.equal_ellipse_of_aperiodicComplexDelta` in [`AperiodicComplex.lean`](Papers/arxiv_2210_09954/AperiodicComplex.lean)). At $A = 2/3, B = 1/3$ with $\delta = \delta(A, B)$ from Eq. (23) and $a^2 = (2A - \delta)/\delta$, the printed expression is strictly less than $1$ (`Papers.arxiv_2210_09954.erratum2_ellipse_counterexample`).

### 3. Sign Symmetry of the Real-Singularity Elliptic Sine Map for $A < -1$ (`template.tex`, Section 5.2.3, Eqs. (43)–(47), lines 448–452)

- **Compiled statement**: Section 5 (line 400) treats an exterior real singularity $A \in \mathbb{R}$ with $|A| > 1$ and requires $x(\pm 1) = \pm 1$ with the branch singularity at $A$. In Section 5.2.3 (lines 448–452), the parameters $c_1 = 17 - 80A^2 + 64A^4$, $c_2 = (4A^2 - 3)|A|\sqrt{A^2 - 1}$, and $m$ depend only on $|A|$, and Eq. (47) defines
  $$x(t) = \frac{h(t) + 2\sqrt{m}\left(1 + h(t) + h(t)^2\right) + m\,h(t)}{(1 + h(t))^2 \left(1 + \sqrt{m}\right) m^{1/4}}.$$
  Because $h(t)$ and $m$ depend only on $|A|$, this formula is invariant under $A \mapsto -A$ and sends the critical branch value $h = 1$ to $|A| > 0$ rather than $A$ whenever $A < -1$.
- **Counterexample and formalization**: At $A = -4/3 < -1$, `ellipticRealMapPaper (-4 / 3)` equals `ellipticRealMapPaper (4 / 3)` pointwise and maps $h = 1$ to $4/3 \ne -4/3$ (`Papers.arxiv_2210_09954.erratum3_ellipticReal_neg_A_counterexample` in [`AperiodicReal.lean`](Papers/arxiv_2210_09954/AperiodicReal.lean)). Applying the signed reflection $x_{\mathrm{rep}}(A, t) = \mathrm{sgn}(A)\,x_{\mathrm{paper}}(A, \mathrm{sgn}(A)\,t)$ (`Papers.arxiv_2210_09954.ellipticRealMapRepaired`) agrees with Eq. (47) for $A > 1$, satisfies $x_{\mathrm{rep}}(\pm 1) = \pm 1$, and places the critical singularity at $A$ for every $|A| > 1$.

### 4. Radius Constant and Curvature Definitions in the Fiber Surface Jacobian (`template.tex`, Section 7, Eq. (67), lines 592–594)

- **Compiled statement**: For the tubular fiber surface $\bm y(s, t) = \bm w(s) + \varepsilon \cos(t)\bm N(s) + \varepsilon \sin(t)\bm B(s)$ with radius $\varepsilon = 0.05$ (`template.tex`, line 585) and orthonormal frame $\{\bm T(s), \bm N(s), \bm B(s)\}$ ($\bm T(s) = \bm w'(s)/|\bm w'(s)|$), Eq. (67) (lines 592–594) writes
  $$J(s, t) = \left|\frac{\partial \bm y}{\partial s} \times \frac{\partial \bm y}{\partial t}\right| = 0.1\left(|\bm w'(s)| - 0.1\kappa_1\cos(t) - 0.1\kappa_2\sin(t)\right)$$
  with $\kappa_1 = \bm w'(s)\cdot \bm N(s)$ and $\kappa_2 = \bm w'(s)\cdot \bm B(s)$. Here $0.1$ appears instead of $\varepsilon = 0.05$ (matching an earlier draft radius $\varepsilon = 0.1$), and $\bm w'(s) \cdot \bm N(s) = \bm w'(s) \cdot \bm B(s) = 0$ identically because $\bm w'(s) = |\bm w'(s)|\bm T(s)$ is orthogonal to both $\bm N(s)$ and $\bm B(s)$.
- **Counterexample and formalization**: Differentiating $\bm y(s, t)$ with $\bm N' = -\kappa_1 \bm T + \tau \bm B$ and $\bm B' = -\kappa_2 \bm T - \tau \bm N$, where $\kappa_1(s) = \bm T'(s)\cdot \bm N(s)$ and $\kappa_2(s) = \bm T'(s)\cdot \bm B(s)$, gives
  $$\frac{\partial \bm y}{\partial s} \times \frac{\partial \bm y}{\partial t} = -\varepsilon\left(|\bm w'(s)| - \varepsilon\kappa_1(s)\cos t - \varepsilon\kappa_2(s)\sin t\right)\bm\nu(s, t)$$
  (`Papers.arxiv_2210_09954.crossProduct_fiberSurface_deriv`, `euclidNorm_fiberSurface_crossProduct`, `fiberJacobianRepaired` in [`StokesFlow.lean`](Papers/arxiv_2210_09954/StokesFlow.lean)). At $\varepsilon = 1/20$ and $s = 0$, the printed formula `fiberJacobianPaper 0 t` evaluates identically to $0.1|\bm w'(0)|$ and cannot match $\bigl|\partial_s \bm y \times \partial_t \bm y\bigr|$ at both $t = 0$ and $t = \pi$ (`Papers.arxiv_2210_09954.erratum4_jacobian_counterexample`).

## Source & Attribution

- **Title**: *Decomposition and conformal mapping techniques for the quadrature of nearly singular integrals*
- **Author(s)**: William Mitchell, Abbie Natkin, Paige Robertson, Marika Sullivan, Xuechen Yu, Chenxin Zhu
- **Copyright**: Copyright © 2022–2023 William Mitchell, Abbie Natkin, Paige Robertson, Marika Sullivan, Xuechen Yu, Chenxin Zhu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.09954 (`arXiv:2210.09954`); DOI: https://doi.org/10.1007/s10543-023-00984-w; BIT Numerical Mathematics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All definitions, analytical formulas, boundary-value ODE derivations, endpoint and monotonicity properties, singularity-preimage identities, quadrature error bounds, and the Stokes single-layer hydrostatic zero-velocity theorem in `template.tex` (Sections 2–7) are formalized and proved under standard Lean axioms without additional axioms.

Empirical convergence plots (Figures 1–6 and Figures 8–9 in Sections 3–7) and the floating-point $51 \times 51$ Chebyshev colleague-matrix eigenvalue computation described in Section 7.2 are numerical experiments rather than mathematical theorems; the benchmark integrands ($f_1$–$f_4$, $g_1$–$g_4$, $h_1$–$h_4$), branch-point locations, 16-panel centerline partition, and exact singularity equations (Eqs. (69)–(70)) underlying those experiments are formalized explicitly.

Four minor formula discrepancies in `template.tex` were identified during formalization, proved false via explicit counterexamples in Lean, and repaired; see `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2210_09954.lean`](Papers/arxiv_2210_09954/) — Root umbrella importing all formalization modules for `arXiv:2210.09954`.
- [`Papers/arxiv_2210_09954/TrapezoidRule.lean`](Papers/arxiv_2210_09954/TrapezoidRule.lean) — Section 2, Theorem 2.1 geometric convergence bound $4\pi M / (e^{\lambda n} - 1)$ (Eq. (1)) for the periodic trapezoidal rule on open horizontal strips $\{z : |\mathrm{Im}\,z| < \lambda\}$, centered periodic trapezoidal quadrature on $[-\pi, \pi]$, and the analytic benchmark $(3 - \cos z)^{-1}$.
- [`Papers/arxiv_2210_09954/GaussLegendreRule.lean`](Papers/arxiv_2210_09954/GaussLegendreRule.lean) — Section 2, Theorem 2.2 geometric convergence bound $C(\rho) M / \rho^{2n}$ (Eq. (2)) for $n$-point Gauss–Legendre quadrature on open Bernstein ellipses $E_\rho$, af Klinteberg and Barnett's ellipse parameter $\rho(z) = \max(\|z \pm \sqrt{z^2 - 1}\|)$ (Eq. (3)), and the analytic benchmark $(z - 2)^{-1}$.
- [`Papers/arxiv_2210_09954/EllipticConformal.lean`](Papers/arxiv_2210_09954/EllipticConformal.lean) — Parameter-convention complete elliptic integral $K(m)$, Jacobi amplitude and elliptic functions $\mathrm{am}(u, m)$, $\mathrm{sn}(u, m)$, $\mathrm{cn}(u, m)$, $\mathrm{dn}(u, m)$, principal complex arcsine, and Schwarz's ellipse-to-disk conformal map $h(t) = m^{1/4}\mathrm{sn}\!\left(\frac{2K(m)}{\pi}\arcsin t, m\right)$ with enlarged Bernstein ellipse parameter $\rho = \exp\!\left(\frac{\pi K(1 - m)}{4 K(m)}\right)$.
- [`Papers/arxiv_2210_09954/Periodic.lean`](Papers/arxiv_2210_09954/Periodic.lean) — Section 3 two-panel Gauss–Legendre subdivision at $\delta(B)$ (Eqs. (4)–(5)), change-of-variables periodic trapezoidal quadrature (Eq. (6)), Tee–Trefethen's Jacobi amplitude map (Eqs. (7) and (9), including Note 1 counterexample), Berrut–Elefante's boundary correspondence map (Eqs. (13)–(16)), the iterated sine map (Eqs. (17)–(19)), and Section 6.1 periodic benchmarks $f_1, \dots, f_4$ (Eqs. (49)–(52)).
- [`Papers/arxiv_2210_09954/AperiodicComplex.lean`](Papers/arxiv_2210_09954/AperiodicComplex.lean) — Section 4 optimal interval decomposition $\delta(A, B) \in (-1, 1)$ (Eqs. (20) and (23), including Note 2 counterexample and equal-ellipse theorem), change-of-variables Gauss–Legendre quadrature (Eq. (24)), the hyperbolic sine map (Eqs. (25)–(27)), Tee–Hale's elliptic sine map (Eqs. (28)–(33)), Jafari-Varzaneh and Hosseini's composite map (Eqs. (34)–(35)), Elliott–Johnston's iterated sinh map (Eqs. (36)–(37)), and Section 6.2 nonreal benchmarks $g_1, \dots, g_4$ (Eqs. (53)–(56)).
- [`Papers/arxiv_2210_09954/AperiodicReal.lean`](Papers/arxiv_2210_09954/AperiodicReal.lean) — Section 5 exterior real-line subdivision $\delta(A) = \mathrm{sgn}(A)(|A| - \sqrt{A^2 - 1})$ (Section 5.1, Eq. (38)), quadratic transformation (Eqs. (39)–(40)), exponential transformation (Eqs. (41)–(42)), Jacobi elliptic sine transformation (Eqs. (43)–(48), including Note 3 counterexample for $A < -1$ and signed reflection repair), and Section 6.3 real benchmarks $h_1, \dots, h_4$ (Eqs. (57)–(60)).
- [`Papers/arxiv_2210_09954/StokesFlow.lean`](Papers/arxiv_2210_09954/StokesFlow.lean) — Section 7 Stokes single-layer potential kernel (Eq. (61)), slender toroidal fiber surface $\bm y(s, t)$ with reference-axis orthonormal frame $\{\bm T, \bm N, \bm B\}$ (Eqs. (62)–(66)), Darboux surface cross product and Jacobian (Eq. (67), including Note 4 counterexample and repaired Jacobian), exact hydrostatic zero-velocity theorem (Eq. (68)), inner periodic singularity formula $t^*$ (Eq. (69)), outer singularity equation (Eq. (70)), and 16-panel centerline decomposition.
- `## Formalization Notes` — Statement discrepancies in `template.tex` with compiling Lean counterexamples and amended statements.
