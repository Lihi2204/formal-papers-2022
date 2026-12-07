# Non-exponential decay in classical stochastic processes with memory (`arXiv:2205.13889v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Non-exponential decay in classical stochastic processes with memory*
- **Author(s)**: Maciej Rybczyński, Zbigniew Włodarczyk
- **Copyright**: Copyright © 2022 Maciej Rybczyński, Zbigniew Włodarczyk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.13889 (`arXiv:2205.13889v3`); DOI: https://doi.org/10.5506/APhysPolB.54.2-A2; Acta Phys. Pol. B 54, 2-A2 (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical definitions, derivations, and quantitative bounds of `arXiv:2205.13889v3` (`zeno_par_APPB.tex`, Sections 2–5, Appendix A, and the analytical inequalities illustrated in Figures 1–2) inside `namespace Papers.arxiv_2205_13889`. Section 1 summarizes background literature and Section 6 summarizes the physical interpretation of Sections 2–5; every mathematical definition, derivation, identity, asymptotic expansion, and Figure 1–2 bound (`FIG1_S-v3.pdf`, `FIG1_S-v3-add3.pdf`) in Sections 2–5 and Appendix A is formally proved, and six statement discrepancies in the preprint are documented with formal counterexamples and verified repairs under [## Formalization Notes](#formalization-notes).

## Module Map

| Module | Paper Coverage | Main Contents & Canonical Carriers |
| :--- | :--- | :--- |
| [`Papers/arxiv_2205_13889.lean`](Papers/arxiv_2205_13889/) | Root export | Public re-export of all six submodules |
| [`QuantumZeno.lean`](Papers/arxiv_2205_13889/QuantumZeno.lean) | Sec. 2 (Eqs. (2)–(4)) | Unitary evolution (`NormedSpace.exp`), Hamiltonian variance (`QuantumInformation.variance`), quadratic Taylor expansion, `S(t/n)^n → 1` (`quantumZeno_iterated_tendsto_one`), Pauli-$X$ witness |
| [`MemoryMaster.lean`](Papers/arxiv_2205_13889/MemoryMaster.lean) | Sec. 3, Part 1 (Eqs. (5)–(10), Footnote 3) | Lorentzian spectrum & exponential correlator via `cauchyPDFReal`, half-/full-line Fourier integrals, Footnote 3 discrepancy, ensemble averaging (`master_expectation_isMasterVolterraSol`), Volterra–ODE equivalence, `ODE.IsSecondOrderLinearSolOn` bridge, Bernoulli master witness |
| [`SurvivalDynamics.lean`](Papers/arxiv_2205_13889/SurvivalDynamics.lean) | Secs. 3–4 (Eqs. (11)–(14), Figs. 1–2) | Overdamped, critical, and underdamped analytical solutions, weighted-energy uniqueness resolving Line 113 discrepancy, large-$t$ exponential and $O(\lvert t\rvert^3)$ short-time asymptotics, Fig. 1 monotonicity/ordering in $A$, Fig. 2 parabolic lower bound, superposition representation with Line 167/173 discrepancies, underdamped zeros & `ODE.DampedOscillation` bridge |
| [`CorrelatedMeasurements.lean`](Papers/arxiv_2205_13889/CorrelatedMeasurements.lean) | Sec. 5 (Eqs. (15)–(19)) | Measure-theoretic conditioning (`ProbabilityTheory.cond`), sequential bin ratio `condQuadSurvival` and telescoping product independent of $n$, strict non-multiplicativity (`isMasterVolterraSol_not_multiplicative`), covariance matrix `noiseCovMatrix` (`Matrix.PosSemidef`), joint quadratic survival (`1 - c t^2`), Bernoulli/product-Bernoulli witnesses |
| [`LaplaceSolution.lean`](Papers/arxiv_2205_13889/LaplaceSolution.lean) | App. A, Part 1 (Eqs. (A1), (A3)–(A5)) | Kernel Laplace transform `kernelLaplace`, rational form `meanLaplaceRational` with Line 267 discrepancy, derivative/convolution rules, pathwise Eq. (A1), exact 2D noise Laplace transform with Line 264 / Eq. (A5) discrepancy, two-time covariance identity Eq. (A3), Cauchy-frequency & Bernoulli stochastic witnesses |
| [`BromwichInversion.lean`](Papers/arxiv_2205_13889/BromwichInversion.lean) | App. A, Part 2 (Eqs. (A1)–(A2), residues) | Characteristic polynomial factorizations, explicit `TauCeti.Contour.residue` sums across all three damping regimes, rectangular contour Bromwich inversion (`classicalResidueTheorem_starConvex`, `bromwich_rect_tendsto_survival`), `HasHalfPlaneDecay` & `bromwichHalfPlaneReal` Laplace-inversion bridges (`bromwichHalfPlaneReal_eq_survival`, `laplaceTransform_bromwichPathwise_eq`), end-to-end stochastic Eq. (12) variance Taylor theorem (`stochastic_master_survival_eq_and_taylor`), $A = 0.3$ witness |

## Formalization Notes

The items below record six Case-1 statement discrepancies identified in the compiled LaTeX source of Maciej Rybczyński and Zbigniew Włodarczyk, *Non-exponential decay in classical stochastic processes with memory*, `arXiv:2205.13889v3` (`zeno_par_APPB.tex`), together with the verified repairs and compiling counterexamples inside `namespace Papers.arxiv_2205_13889` (all downstream formulas in the paper use the repaired expressions):

1. **Lorentzian Noise Correlator Integral and Exponent Sign (Footnote 3, `zeno_par_APPB.tex:94`)**:
   - **Compiled statement**: Footnote 3 writes
     $$\langle \eta(0)\eta(t) \rangle = \int_0^{\infty} G(\omega) e^{i\omega t}\,d\omega = \langle \eta^2 \rangle e^{|t|/\tau}$$
     with $G(\omega) = \langle\eta^2\rangle \tau / (1 + \omega^2 \tau^2)$.
   - **Discrepancy & repair**: The exponent on the right-hand side has $+|t|/\tau$ instead of the decaying $-|t|/\tau$ printed in Eq. (8), and for $v = \langle\eta^2\rangle > 0$, $\tau > 0$, $t > 0$, the half-line integral $\int_0^\infty G(\omega) e^{i\omega t}\,d\omega$ has real part $\frac{\pi}{2} v e^{-|t|/\tau}$ while the full-line Fourier integral satisfies $\int_{-\infty}^\infty G(\omega) e^{i\omega t}\,d\omega = \pi v e^{-|t|/\tau}$.
   - **Formalization (`MemoryMaster.lean`)**: Repaired integrals `Papers.arxiv_2205_13889.integral_lorentzianSpectrum_cexp`, `Papers.arxiv_2205_13889.integral_lorentzianSpectrum_cos`, `Papers.arxiv_2205_13889.integral_Ioi_lorentzianSpectrum_cos`; general discrepancy and concrete counterexample ($v = 1$, $\tau = 1$, $t = 1$) in `Papers.arxiv_2205_13889.footnote_lorentzian_discrepancy` and `Papers.arxiv_2205_13889.footnote_lorentzian_counterexample`.

2. **Initial Condition for the Second-Order ODE (`zeno_par_APPB.tex:113`)**:
   - **Compiled statement**: Immediately after Eq. (10), $\frac{d^2 S(t)}{dt^2} + \frac{1}{\tau}\frac{dS(t)}{dt} + \gamma S(t) = 0$, the printed initial conditions read $S(t=0) = 0$ and $\left.\frac{dS(t)}{dt}\right|_{t=0} = 0$, followed directly by Eq. (11) where $S(0) = 1$.
   - **Discrepancy & repair**: Uniqueness for the homogeneous linear ODE on $[0, \infty)$ forces $S(t) = 0$ identically when $S(0) = 0$ and $S'(0) = 0$, contradicting Eq. (11) ($S(0) = 1$, also stated on `zeno_par_APPB.tex:173`). The intended initial condition is $S(0) = 1$ (with $S'(0) = 0$).
   - **Formalization (`SurvivalDynamics.lean`)**: Repaired initial-value predicate `Papers.arxiv_2205_13889.IsDampedDecayODEOn` and uniqueness/solution theorems `Papers.arxiv_2205_13889.eq_zero_of_dampedDecay_zero_init_Ici`, `Papers.arxiv_2205_13889.isDampedDecayODEOn_unique_on_Ici`, `Papers.arxiv_2205_13889.eq_survivalOverdamped_of_isDampedDecayODEOn`; discrepancy and counterexample ($A = 0.3$, $\tau = 1$, $\gamma = 91/400$) in `Papers.arxiv_2205_13889.line113_erratum_contradicts_eq11` and `Papers.arxiv_2205_13889.line113_erratum_counterexample`.

3. **Second Superposition Time Constant $\tau_b$ (`zeno_par_APPB.tex:167`)**:
   - **Compiled statement**: For Eq. (13), $S(t) = \omega_a \exp(-t/\tau_a) - \omega_b \exp(-t/\tau_b)$, the printed constants are $\tau_a = 2\tau/(1-A)$ and $\tau_b = 2\tau(1+A)$.
   - **Discrepancy & repair**: Matching the decaying exponents of Eq. (11) requires $\tau_b = 2\tau/(1+A)$ rather than $2\tau(1+A)$; for all $\gamma > 0$, $\tau > 0$, $4\gamma\tau^2 < 1$, and $t > 0$, substituting $\tau_b = 2\tau(1+A)$ yields a strictly smaller value than Eq. (11).
   - **Formalization (`SurvivalDynamics.lean`)**: Repaired identity `Papers.arxiv_2205_13889.survivalSuperposition_eq_survivalOverdamped`; discrepancy and counterexample ($\tau = 1$, $A = 1/2$, $\gamma = 3/16$, $t = 1$) in `Papers.arxiv_2205_13889.erratum_L167_tau_b_discrepancy` and `Papers.arxiv_2205_13889.erratum_L167_counterexample`.

4. **Linear-Decay Superposition Regime and Sign Flip (`zeno_par_APPB.tex:173`)**:
   - **Compiled statement**: Line 173 states that for $\omega_a/\tau_a^2 = \omega_b/\tau_b^2$ and $\tau_a < \tau_b$ (with $\omega_a - \omega_b = 1$), $S(t) \simeq 1 - (\omega_b/\tau_b - \omega_a/\tau_a) t$.
   - **Discrepancy & repair**: Under $\omega_a - \omega_b = 1$, $\omega_a/\tau_a^2 = \omega_b/\tau_b^2$, and $0 < \tau_a < \tau_b$, both weights are forced strictly negative ($\omega_a = -\tau_a^2/(\tau_b^2 - \tau_a^2) < 0$, $\omega_b = -\tau_b^2/(\tau_b^2 - \tau_a^2) < 0$) and $\omega_b/\tau_b - \omega_a/\tau_a = -1/(\tau_a + \tau_b) < 0$, so the true Eq. (14) linear term $+(\omega_b/\tau_b - \omega_a/\tau_a)t$ gives $S(t) = 1 - \frac{t}{\tau_a + \tau_b} + O(|t|^3)$, whereas $1 - (\omega_b/\tau_b - \omega_a/\tau_a)t = 1 + \frac{t}{\tau_a + \tau_b} > 1$ for $t > 0$.
   - **Formalization (`SurvivalDynamics.lean`)**: Repaired identity and characterization `Papers.arxiv_2205_13889.superposition_linear_rate_identity`, `Papers.arxiv_2205_13889.erratum_L173_sign_and_weights`; counterexample ($\tau_a = 1 < 2 = \tau_b$, $\omega_a = -1/3$, $\omega_b = -4/3$, $t = 1$, and nonexistence of positive weights) in `Papers.arxiv_2205_13889.erratum_L173_counterexample`.

5. **Missing $\tau$ Factor in 2D Noise Correlator Laplace Transform (Eq. (A5), `zeno_par_APPB.tex:264`)**:
   - **Compiled statement**: Eq. (A5) prints $\langle N(s) N(s') \rangle = \frac{\gamma(2 + \tau s + \tau s')}{(s + s')(1 + \tau s)(1 + \tau s')}$.
   - **Discrepancy & repair**: Integrating $\int_0^\infty\!\!\int_0^\infty e^{-s t - s' t'} \gamma e^{-|t-t'|/\tau}\,dt'\,dt$ for $\tau > 0$ and $\mathrm{Re}(s), \mathrm{Re}(s') > 0$ yields an extra factor of $\tau$ in the numerator: $\frac{\gamma \tau (2 + \tau s + \tau s')}{(s + s')(1 + \tau s)(1 + \tau s')}$.
   - **Formalization (`LaplaceSolution.lean`)**: Repaired transforms `Papers.arxiv_2205_13889.noiseLaplace2D_expCorrelator`, `Papers.arxiv_2205_13889.noiseLaplace2D_stochastic_eq`; discrepancy and counterexample ($\gamma = 1$, $\tau = 2$, $s = s' = 1$, giving $2/3 \neq 1/3$) in `Papers.arxiv_2205_13889.noiseLaplace2D_l264_discrepancy` and `Papers.arxiv_2205_13889.noiseLaplace2D_l264_counterexample`.

6. **Missing $\tau$ Factor in Characteristic Quadratic (`zeno_par_APPB.tex:267`)**:
   - **Compiled statement**: Line 267 states that the zeros of $s + K(s)$ are the solutions of $s + \tau s^2 + \gamma = 0$.
   - **Discrepancy & repair**: With $K(s) = \tau\gamma / (\tau s + 1)$ from Eq. (A4), clearing the denominator gives $s + K(s) = (\tau s^2 + s + \tau\gamma) / (\tau s + 1)$, so the constant term is $\tau\gamma$ rather than $\gamma$.
   - **Formalization (`LaplaceSolution.lean`)**: Repaired characteristic polynomial `Papers.arxiv_2205_13889.charPoly` with `Papers.arxiv_2205_13889.add_kernelLaplace_eq` and `Papers.arxiv_2205_13889.add_kernelLaplace_eq_zero_iff`; discrepancy and counterexamples ($\tau = 2$, $\gamma = 1/18$, $s = -1/3$, and $\gamma = 1/8$, $s = -1/4$) in `Papers.arxiv_2205_13889.charPoly_l267_discrepancy` and `Papers.arxiv_2205_13889.charPoly_l267_counterexample`.

- **Harmless notation conventions handled directly**:
  - `zeno_par_APPB.tex:212`: subscript $t_t$ in $\sum_i^n t_t$ denotes $t_i$.
  - `zeno_par_APPB.tex:254` (Eq. (A3)): the left-hand side writes $(P(t) - \langle P(t)\rangle)^2$ for the two-time covariance $\mathrm{Cov}(P(t), P(t'))$ inverted on the right-hand side.
  - `zeno_par_APPB.tex:259` (Eq. (A4)): $K(t) = \frac{\tau\gamma}{\tau s + 1}$ writes $K(t)$ for $K(s)$.

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2205_13889
```
