# Similarity reductions of peakon equations: the $b$-family

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

During formalization of Lucy E. Barnes and Andrew N. W. Hone, *Similarity reductions of peakon equations: the $b$-family* (`arXiv:2201.00265v5`, `main.tex`), two typographical discrepancies were identified in the printed source and resolved with compiling Lean counterexamples and amended theorems.

### 1. Sign of the Reciprocal Term in Theorem 2.1

- **Source location**: `main.tex`, Section 2, Theorem 2.1 (line 543, `arXiv:2201.00265v5`).
- **Note**: Equation (2.1) (line 429) defines the integration constant $d$ via $(U - c)P + d = 0$, i.e., $U = c - d/P$ (used consistently throughout lines 443, 455, and 512, in the definitions of $F(P)$ and $F^*(P)$ in (2.4) and (2.9), and in Examples 2.2–2.4). In Theorem 2.1 (line 543), the parametric velocity formula is printed with a plus sign as $U(Z) = c + d/P(Z)$ alongside $F^*(P) = 1 - 2cd^{-1}P + eP^2 - \frac{2P^{b+1}}{d(b-1)}$ (2.9). Under the hodograph relation $dz = dZ / P(Z)$, setting $U(Z) = c + d/P(Z)$ violates both $(U - c)P + d = 0$ and the second-order profile equation $U_{zz} - U + P^b = 0$ (2.2).
- **Counterexample and formalization**:
  - Counterexample (`Papers.arxiv_2201_00265.travellingWave_hodograph_printed_sign_counterexample` in [`TravellingWaveHodograph.lean`](Papers/arxiv_2201_00265/TravellingWaveHodograph.lean)): for $b = -1$, $c = 0$, $d = -4/3$, $e = -1/4$ on the open interval $(0, \pi)$ containing $Z_0 = \pi/2$ (with $z_0 = 0$), the explicit profile $P_{\mathrm{hod}}(Z) = \sin(Z/2)$ solves $(P_{\mathrm{hod}, Z})^2 = F^*(P_{\mathrm{hod}}) = \frac{1}{4}(1 - P_{\mathrm{hod}}^2)$ identically on $(0, \pi)$ with constructive unit-Wronskian positive Schrödinger wavefunctions $\psi_\pm$ and local inverse $Z(z)$ near $z_0 = 0$ satisfying all hypotheses of Theorem 2.1. The printed formula $\tilde{U}_{\mathrm{print}}(z) = c + d/\tilde{P}(z)$ gives $(\tilde{U}_{\mathrm{print}}(0) - c)\tilde{P}(0) + d = 2d = -\frac{8}{3} \ne 0$ and $\tilde{U}_{\mathrm{print}, zz}(0) - \tilde{U}_{\mathrm{print}}(0) + \tilde{P}(0)^{-1} = 2\tilde{P}(0)^{-1} \ne 0$, whereas $\tilde{U}_{\mathrm{rep}}(z) = c - d/\tilde{P}(z)$ satisfies both.
  - Amended statements (`Papers.arxiv_2201_00265.travellingWave_hodograph_parametric_repaired` and `Papers.arxiv_2201_00265.travellingWave_hodograph_repaired_constructive` in [`TravellingWaveHodograph.lean`](Papers/arxiv_2201_00265/TravellingWaveHodograph.lean)): using $U(Z) = c - d/P(Z)$ restores exact equivalence with $(U - c)P + d = 0$ and $U_{zz} - U + P^b = 0$ and constructs local travelling-wave solutions of the $b$-family PDE.

### 2. Coefficient in the $a = 9$ Entry of Table 2

- **Source location**: `main.tex`, Section 3, Example 3.4, Table 2 (line 1078, `arXiv:2201.00265v5`).
- **Note**: In the $a = 9$ ($\beta = 12$) row for the Degasperis–Procesi rational similarity solution $P_9(Z)$ expressed in terms of $\zeta = 4(Z/3)^{3/4}$, the $\zeta^3$ term in the second denominator factor is printed as $-192000\,\zeta^3$ (`64\ze^6-960\ze^5+6000\ze^4-192000\ze^3+31500\ze^2-23940\ze+4725`). With $-192000\,\zeta^3$, the rescaled function $w_9(\zeta) = P_9 / (\zeta/4)^{1/3}$ does not satisfy the third Painlevé equation (1.20) for $(\alpha, \beta, \gamma, \delta) = (0, 12, 1, -1)$ (nor does it agree with the Bäcklund iteration from $a = 6$).
- **Counterexample and formalization**:
  - Counterexample (`Papers.arxiv_2201_00265.dpAlgW9_printed_table2_counterexample` in [`DegasperisProcesiPainleve.lean`](Papers/arxiv_2201_00265/DegasperisProcesiPainleve.lean)): evaluating the printed $a = 9$ expression at $\zeta = 2$ yields a nonzero Painlevé III residual $\frac{34340930914384730732428800}{198710553909161717158027} \ne 0$.
  - Amended statements (`Papers.arxiv_2201_00265.dpAlgW9_solves_painleveIII` and `Papers.arxiv_2201_00265.dpAlgP9_solves_piiib3` in [`DegasperisProcesiPainleve.lean`](Papers/arxiv_2201_00265/DegasperisProcesiPainleve.lean)): replacing $-192000\,\zeta^3$ by $-19200\,\zeta^3$ makes $w_9(\zeta)$ satisfy Painlevé III (1.20) for $(\alpha, \beta, \gamma, \delta) = (0, 12, 1, -1)$ away from its poles and lifts $P_9(Z)$ to a solution of (3.20) at $a = 9$.

## Source & Attribution

- **Title**: *Similarity reductions of peakon equations: the $b$-family*
- **Author(s)**: Lucy E. Barnes, Andrew N. W. Hone
- **Copyright**: Copyright © 2022 Lucy E. Barnes, Andrew N. W. Hone (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.00265 (`arXiv:2201.00265v5`); DOI: https://doi.org/10.1134/S0040577922080104; arXiv nlin.SI (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete Lean 4 formalization of Lucy E. Barnes and Andrew N. W. Hone, *Similarity reductions of peakon equations: the $b$-family* (`arXiv:2201.00265v5`, `main.tex`). All definitions, propositions, lemmas, theorems, examples, and explicit algebraic solution tables across Sections 1–4 are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.

All declarations live inside `namespace Papers.arxiv_2201_00265` and are re-exported by [`Papers/arxiv_2201_00265.lean`](Papers/arxiv_2201_00265/).

## Section-to-Module Mapping

- **Section 1 — Introduction**
  - [`Introduction.lean`](Papers/arxiv_2201_00265/Introduction.lean): Dispersionless $b$-family PDE $u_t - u_{xxt} + (b + 1)u u_x = b u_x u_{xx} + u u_{xxx}$ (1.1) and momentum density formulation $m_t + u m_x + b u_x m = 0$, $m = u - u_{xx}$ (1.2), shallow-water fluid level $\theta = \sqrt{(11b - 10)/(12b)}$ and Galilean dispersion removal, Helmholtz Green's function $g(x) = \frac{1}{2}\exp(-|x|)$ (1.4), distributional $(1 - D_x^2)g = \delta_0$, and convolution inverse (1.3).
  - [`Peakons.lean`](Papers/arxiv_2201_00265/Peakons.lean): $N$-peakon distributional superposition (1.5) and Hamiltonian ODE system (1.6) with first integrals $H$ and $P$ for arbitrary $N$.
  - [`Variational.lean`](Papers/arxiv_2201_00265/Variational.lean): Conservation law $p_t + (up)_x = 0$ with $p = m^{1/b}$ (1.8), potential $p = \varphi_x$, $u = -\varphi_t/\varphi_x$ (1.9), Lagrangian density (1.7), Euler–Lagrange equation, and PDE solution lift.
  - [`Casimirs.lean`](Papers/arxiv_2201_00265/Casimirs.lean): Bi-factorized Hamiltonian operator $B$ (1.10)–(1.11), Casimir densities $C_1, C_2$ (1.12), annihilation $B(\delta C_i/\delta m) = 0$, and bridge to `TauCeti.eulerLagrange1D`.
  - [`ReciprocalTransform.lean`](Papers/arxiv_2201_00265/ReciprocalTransform.lean): Lagrangian diffeomorphism flow conservation $m(q(x, t), t) q_x(x, t)^b = m(x, 0)$ (1.13), reciprocal transformation (1.14), third-order reciprocal PDE (1.15), second conservation law (1.16), Ermakov–Pinney equation (1.17), constructive Schrödinger product representation $p = \psi_+ \psi_-$ (1.18), ramp similarity solution $u(x, t) = x/((b+1)t)$ (1.19), and Painlevé III (1.20).
- **Section 2 — Travelling Waves and Hodograph Transformation**
  - [`TravellingWaves.lean`](Papers/arxiv_2201_00265/TravellingWaves.lean): Conservation integral $(U - c)P + d = 0$ (2.1), second-order and first-order quadratures ((2.2)–(2.4), $b = 1$), non-existence of decaying waves for $b > 0$, stationary lefton (2.5), and reduced Lagrangians $\bar{L}, \hat{L}$ (2.6)–(2.7), `TauCeti.eulerLagrange1D`, and Legendre Hamiltonian.
  - [`TravellingWaveHodograph.lean`](Papers/arxiv_2201_00265/TravellingWaveHodograph.lean): Reciprocal travelling-wave reduction, hodograph transformation $dZ = P(z)\,dz$ (2.8)–(2.9), hodograph action $L^*$ and Hamiltonian $h^*$, Ermakov potential $V(Z)$ (2.10)–(2.11), sharp constructive and amended Theorem 2.1, and open-interval counterexample to the printed sign in Theorem 2.1.
  - [`TravellingWaveExamples.lean`](Papers/arxiv_2201_00265/TravellingWaveExamples.lean): Camassa–Holm ($b = 2$, Example 2.2) Weierstrass/Lamé parameterizations with joint lemniscatic witness, and $b = -1$ (Example 2.4) conic discriminant and genus-zero periodic and hyperbolic solutions.
  - [`DegasperisProcesiTravelling.lean`](Papers/arxiv_2201_00265/DegasperisProcesiTravelling.lean): Degasperis–Procesi ($b = 3$, Example 2.3) Weierstrass profile $P(Z)$, parametric coordinate $z(Z)$, unit-Wronskian Schrödinger wavefunctions $\psi_\pm(Z)$ satisfying both Schrödinger equations, zero-matching, and joint lemniscatic witness.
- **Section 3 — Scaling Similarity Reductions and Painlevé Equations**
  - [`SimilarityReduction.lean`](Papers/arxiv_2201_00265/SimilarityReduction.lean): Scaling similarity reduction (3.1)–(3.2) to the autonomous third-order ODE (3.3), ramp solution (3.4), $b = 0$ limit (Remark 3.1), reciprocal similarity reduction (3.5)–(3.9), and constructive Theorem 3.2 ((3.10)–(3.12)) with $C^3$ regularity bootstrap.
  - [`SimilarityIntegrability.lean`](Papers/arxiv_2201_00265/SimilarityIntegrability.lean): Kowalewski–Painlevé exponent balances selecting $b \in \{2, 3\}$, non-autonomous Hamiltonian (3.13) and $b = 1$ logarithmic Hamiltonian, and algebraic ramp seed (3.14).
  - [`CamassaHolmPainleve.lean`](Papers/arxiv_2201_00265/CamassaHolmPainleve.lean): Camassa–Holm ($b = 2$) Painlevé III `(2, a, 0, -1)` reduction (3.16), Bäcklund transformations (3.17), Darboux–Crum derivation, logarithmic-derivative sum (3.18), and bilinear Toda tau-function equation (3.19).
  - [`CamassaHolmTable1.lean`](Papers/arxiv_2201_00265/CamassaHolmTable1.lean): Table 1 algebraic solutions and normalized tau functions for $a \in \{0, \pm 2, \pm 4, \pm 6\}$, joint non-vacuity at $Z = 16$, tau-potential identities, Toda ratios, and ramp asymptotics.
  - [`DegasperisProcesiPainleve.lean`](Papers/arxiv_2201_00265/DegasperisProcesiPainleve.lean): Degasperis–Procesi ($b = 3$) Painlevé III `(0, 4a/3, 1, -1)` reduction (3.21), Bäcklund transformations (3.22)–(3.23) and composite shifts, Table 2 rational solutions for $a \in \{0, \pm 3, \pm 6, \pm 9\}$, joint non-vacuity at $\zeta = 100$, ramp asymptotics, and counterexample to the printed $a = 9$ coefficient.
  - [`DegasperisProcesiBessel.lean`](Papers/arxiv_2201_00265/DegasperisProcesiBessel.lean): Bessel-0 cylinder solutions (`Real.besselJ`, `Real.besselYInt`) at $a = 3/2$ (Example 3.4), Forrester–Witte normalization (3.24), iterated Bäcklund hierarchy at $a = 3n + 3/2$ and negative reflections, non-vacuity on $(c_1, c_2) = (1, 0)$, and $b = -1$ quadrature obstruction (Remark 3.5).
- **Section 4 — Conclusions**
  - [`Conclusions.lean`](Papers/arxiv_2201_00265/Conclusions.lean): Fokas–Olver–Rosenau–Qiao (FORQ / modified Camassa–Holm, (4.1)) and Novikov (4.2) cubic peakon equations, expanded flux form, $m^{2/3}$ conservation law, cubic scaling covariance, and scaling similarity reduction to autonomous third-order ODEs.

## Reusable Mathematical Foundations

- `PaperLib.Analysis.Variational.NullLagrangian`: 1D Euler–Lagrange operators `TauCeti.eulerLagrange1D`.
- `PaperLib.Analysis.ODE.CrumDarboux`: analytic Wronskian identities and 1D Schrödinger operators.
- `PaperLib.Analysis.SpecialFunctions.WeierstrassSigma` and `WeierstrassHalfPeriod`: Weierstrass $\sigma$, $\zeta$, and $\wp$ identities on `PeriodPair` (with `TauCeti` uniformization).
- `PaperLib.Analysis.SpecialFunctions.Bessel` and `PaperLib.Analysis.PlanarElasticScattering.CylindricalWave.WeberBessel`: Bessel functions `Real.besselJ` and `Real.besselYInt`.
