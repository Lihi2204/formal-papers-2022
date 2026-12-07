# Formalization of `arXiv:2210.17413`: Asymptotic Properties of Solutions to a Certain Ultrahyperbolic Equation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Maxim N. Demchenko, *"Asymptotic properties of solutions to a certain ultrahyperbolic equation"* (`arXiv:2210.17413v1`), formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *Asymptotic properties of solutions to a certain ultrahyperbolic equation*
- **Author(s)**: Maxim N. Demchenko
- **Copyright**: Copyright © 2022 Maxim N. Demchenko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.17413 (`arXiv:2210.17413v1`); arXiv math.AP (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All compiled definitions, intermediate lemmas, stationary-phase estimates (Lemma 1–Lemma 4), main theorems (Theorem 1, Theorem 2), characteristic rapid-decay estimates, and the $n = 1$ Klein–Gordon–Fock Cauchy specialization of `main.tex` (`arXiv:2210.17413v1`) are formalized inside `namespace Papers.arxiv_2210_17413` and exported from [Papers/arxiv_2210_17413.lean](Papers/arxiv_2210_17413/).

Minor typographical discrepancies identified in `main.tex` (such as remainder exponent signs in Lemma 4 and Section 5, the $M = 2$ vs. $M = -1$ gradient rate in Section 7, and the missing $2\pi$ normalization in the $n = 1$ Klein–Gordon–Fock Cauchy density) are documented with formal counterexamples and sharp repairs under `## Formalization Notes` below. Both Theorem 1–2 and the Section 7 Cauchy/characteristic results have explicit non-vacuity witnesses (`exists_nonvacuous_timelike_asymptotics_and_scattering` and `exists_nonvacuous_kgf_cauchy_and_characteristic_decay`) under standard Lean axioms.

## Formalization Notes

The following minor typographical discrepancies were identified in `main.tex` (`arXiv:2210.17413v1`) during formalization, together with their sharp repairs and Lean proofs under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Remainder exponent sign in Lemma 4 and Section 5 (`main.tex:594, 652, 904`)**:
   - **Source text**: Lemma 4 (Eq. (30) at `main.tex:594`) and its proof (`main.tex:652`) print $+ O(s^{(n+1)/2})$ as $s \to +\infty$, and Section 5 (`main.tex:904`) prints $+ O(s^{(d+n+1)/2})$ for the local chart integral Eq. (37).
   - **Repair**: Both remainders carry negative exponents, $O(s^{-(n+1)/2})$ in Lemma 4 and $O(s^{-(d+n+1)/2})$ in Section 5, matching the timelike asymptotic definition Eq. (2) at `main.tex:83`.
   - **Formalization**: `Papers.arxiv_2210_17413.pvStationaryPhase_asymp` ([PVStationaryPhase.lean](Papers/arxiv_2210_17413/PVStationaryPhase.lean)) proves the sharp $O(s^{-(n+1)/2})$ remainder bound, `Papers.arxiv_2210_17413.pvStationaryPhase_asymp_pos_pow` ([PVStationaryPhaseAt.lean](Papers/arxiv_2210_17413/PVStationaryPhaseAt.lean)) derives the weaker literal printed bound $O(s^{(n+1)/2})$, and `Papers.arxiv_2210_17413.particularSolution_timelike_asymp` ([ParticularAsymptotics.lean](Papers/arxiv_2210_17413/ParticularAsymptotics.lean)) establishes the sharp $O(s^{-(d+n+1)/2})$ expansion.

2. **Characteristic phase gradient lower bound exponent in Section 7 (`main.tex:1009, 1012`)**:
   - **Source text**: `main.tex:1009` states $1 - |\xi|/\sqrt{\xi^2 + m^2} \ge C_m / (1 + |\xi|)$, and `main.tex:1012` asserts that condition (23) ($|\partial \Phi(x)| \ge C(1 + |x|)^{-M}$) holds with $M = -1$.
   - **Repair**: Since $1 - |\xi|/\sqrt{\xi^2 + m^2} = m^2 / \bigl(\sqrt{\xi^2 + m^2}(\sqrt{\xi^2 + m^2} + |\xi|)\bigr) \sim m^2 / (2|\xi|^2)$ as $|\xi| \to \infty$, no bound of order $(1 + |\xi|)^{-1}$ holds for $C_m > 0$, and the smallest admissible exponent in Eq. (23) is $M = 2$ rather than $M = -1$. The rapid decay conclusion $O(|s|^{-N})$ from Lemma 1 still holds because Lemma 1 applies for any polynomial weight $(1 + |x|)^{-M}$.
   - **Formalization**: [CharacteristicDecay.lean](Papers/arxiv_2210_17413/CharacteristicDecay.lean) establishes the $(1 + \|p\|)^{-2}$ lower bound (`M = 2`) and applies `Papers.arxiv_2210_17413.nonstationaryPhase_schwartz_decay` to prove `Papers.arxiv_2210_17413.homogeneousSolution_characteristic_decay` and `Papers.arxiv_2210_17413.homogeneousSolution_characteristic_decay_atBot`.

3. **Typographical omission of $\partial_t$ in the Klein–Gordon–Fock Cauchy data (`main.tex:1021`)**:
   - **Source text**: `main.tex:1021` prints $u|_{t=0} = u_0,\; u|_{t=0} = u_1$.
   - **Repair**: The second condition is the time derivative $\partial_t u|_{t=0} = u_1$.
   - **Formalization**: `Papers.arxiv_2210_17413.kgfCauchy_initial_value` ($u(x, 0) = u_0(x)$) and `Papers.arxiv_2210_17413.kgfCauchy_initial_deriv` ($\partial_t u(x, 0) = u_1(x)$) in [CharacteristicDecay.lean](Papers/arxiv_2210_17413/CharacteristicDecay.lean).

4. **Missing $2\pi$ factor in the Klein–Gordon–Fock Cauchy density (`main.tex:1027`)**:
   - **Source text**: `main.tex:1027` prints $A(\xi, \pm 1) = \frac{\hat{u}_0(\xi)}{2} \pm \frac{i\hat{u}_1(\xi)}{2\sqrt{\xi^2 + m^2}}$ for substitution into Eq. (6) (`main.tex:196`).
   - **Repair**: Because Eq. (6) has prefactor $(2\pi)^{-d-1}$ for $n = 1$ whereas the $d$-dimensional spatial Fourier inversion formula carries $(2\pi)^{-d}$, the literal expression at `main.tex:1027` produces $(2\pi)^{-1} u_0$ and $(2\pi)^{-1} u_1$ instead of $u_0$ and $u_1$. Scaling by $2\pi$ gives $A(\xi, \pm 1) = \pi \hat{u}_0(\xi) \pm \frac{i\pi \hat{u}_1(\xi)}{\sqrt{\xi^2 + m^2}}$.
   - **Formalization**: `Papers.arxiv_2210_17413.kgfUnscaledDensity_cauchy_counterexample` ([CharacteristicDecay.lean](Papers/arxiv_2210_17413/CharacteristicDecay.lean)) proves that the unscaled density `Papers.arxiv_2210_17413.kgfUnscaledDensity` fails $u(0, 0) = u_0(0)$ for Gaussian data $u_0$, while `Papers.arxiv_2210_17413.kgfCauchyDensity` satisfies `kgfCauchy_initial_value`, `kgfCauchy_initial_deriv`, `kgfCauchy_timelike_asymp`, `kgfCauchy_characteristic_decay`, and `kgfCauchy_characteristic_decay_atBot`.

5. **Lowercase symbol in characteristic integral (`main.tex:1002`)**:
   - **Source text**: `main.tex:1002` prints $a(\xi, \sigma)$ inside the $d\xi\, dS_\sigma$ integral instead of $A(\xi, \sigma)$ as defined in Eq. (6) (`main.tex:196–202`).
   - **Formalization**: `Papers.arxiv_2210_17413.homogeneousSolution_characteristic_decay` ([CharacteristicDecay.lean](Papers/arxiv_2210_17413/CharacteristicDecay.lean)) uses the mass-shell representation `homogeneousSolution` with `sphericalDensity m a` ($A(\xi, \sigma)$).

## Key Results & Source Correspondence

| Paper Reference (`main.tex`) | Lean Declaration (`Papers.arxiv_2210_17413.*`) | Module |
| :--- | :--- | :--- |
| Eq. (1), (2), (4), (5), (6), (7), (10), (11) | `ultrahyperbolicOp`, `HasTimelikeAsymptotics`, `particularSolution`, `homogeneousSolution`, `ultrahyperbolicSolution`, `asymptoticCoeffPlus`, `asymptoticCoeffMinus`, `pvIntegral`, `schwartzFunctional` | `Defs.lean` |
| Eq. (13), (14), (15) | `tendsto_pvTruncated`, `norm_pvIntegral_le`, `pvIntegral_eq_integral_pvIntegral1D` | `PrincipalValue.lean` |
| Eq. (18) | `pvIntegral1D_comp_monotone` | `PrincipalValueChangeVar.lean` |
| Eq. (16) | `hasFDerivAt_pvIntegral`, `contDiff_pvIntegral` | `PDESolution.lean` |
| Eq. (1), (6) (homogeneous PDE) | `contDiff_homogeneousSolution`, `ultrahyperbolicOp_homogeneousSolution` | `HomogeneousSolution.lean` |
| Eq. (1), (5) (particular PDE) | `contDiff_particularSolution`, `ultrahyperbolicOp_particularSolution` | `ParticularSolutionSmoothness.lean`, `ParticularSolutionPDE.lean` |
| Eq. (22), Lemma 1, Lemma 2 | `HasPolyDerivativeBound`, `nonstationaryPhase_schwartz_decay(_atBot)`, `transversalNonstationaryPhase_pv_decay(_atBot)` | `StationaryPhase.lean` |
| Lemma 3, Eq. (26) | `norm_pvIntegral1D_cexp_sub_le`, `pvIntegral1D_cexp_asymp` | `StationaryPhaseAsymp.lean` |
| Lemma 4, Eq. (30) | `pvStationaryPhase_asymp`, `pvStationaryPhase_asymp_pos_pow`, `pvStationaryPhase_asymp_at` | `PVStationaryPhase.lean`, `PVStationaryPhaseAt.lean` |
| Eq. (40), (39), (41), (42) | `sphereGraph`, `critXiPlus`, `critXiMinus`, `hessian_chartPhase_plus`, `hessian_chartPhase_minus` | `SphereChart.lean`, `PhaseHessian.lean` |
| Section 5 ($u^f$ timelike asymptotics) | `particularSolution_timelike_asymp` | `ParticularAsymptotics.lean` |
| Section 6 ($u^a$ timelike asymptotics) | `homogeneousSolution_timelike_asymp` | `HomogeneousAsymptotics.lean` |
| Theorem 1 | `contDiff_ultrahyperbolicSolution`, `ultrahyperbolicOp_ultrahyperbolicSolution`, `ultrahyperbolicSolution_timelike_asymp`, `theorem_one_timelike_asymp` | `TimelikeAsymptotics.lean` |
| Eq. (8), (9) (antipodal identities) | `asymptoticCoeffPlus_antipodal_homog`, `asymptoticCoeffMinus_antipodal_homog`, `asymptoticCoeffPlus_antipodal_part`, `asymptoticCoeffMinus_antipodal_part` | `TimelikeAsymptotics.lean` |
| Theorem 2 | `isZeroInfiniteOrderOnBall_asymptoticCoeffPlus`, `isZeroInfiniteOrderOnBall_asymptoticCoeffMinus`, `isSchwartzOnMassShell_densityFromAsympPlus`, `isSchwartzOnMassShell_densityFromAsympMinus`, `theorem_two_exist_unique_of_plus`, `theorem_two_exist_unique_of_minus` | `BoundaryRegularity.lean`, `TimelikeAsymptotics.lean` |
| Section 7 (Eq. (44), characteristic decay) | `characteristicRay`, `homogeneousSolution_characteristic_decay(_atBot)` | `CharacteristicDecay.lean` |
| Section 7 ($n = 1$ KGF Cauchy problem) | `kgfUnscaledDensity_cauchy_counterexample`, `kgfCauchyDensity`, `isSchwartzOnMassShell_kgfCauchyDensity`, `contDiff_kgfCauchy`, `ultrahyperbolicOp_kgfCauchy`, `kgfCauchy_initial_value`, `kgfCauchy_initial_deriv`, `kgfCauchy_timelike_asymp`, `kgfCauchy_characteristic_decay(_atBot)` | `CharacteristicDecay.lean` |
| Joint non-vacuity witnesses | `exists_nonvacuous_timelike_asymptotics_and_scattering`, `exists_nonvacuous_kgf_cauchy_and_characteristic_decay` | `TimelikeAsymptotics.lean`, `CharacteristicDecay.lean` |

## Module Inventory

- [Papers/arxiv_2210_17413.lean](Papers/arxiv_2210_17413/): top-level umbrella exporting all 31 paper modules.
- [Defs.lean](Papers/arxiv_2210_17413/Defs.lean): canonical Euclidean/product spaces, surface measure, differential operator, Fourier transforms, mass shell, principal value integrals, solutions, and asymptotic coefficients.
- [SeminormBounds.lean](Papers/arxiv_2210_17413/SeminormBounds.lean): weighted $C^k$ Schwartz functionals $|F|_{k,p}$ and radial integrability.
- [PrincipalValue.lean](Papers/arxiv_2210_17413/PrincipalValue.lean): Cauchy principal value convergence, $|F|_{1,n+1}$ bounds, and Fubini interchange.
- [PrincipalValueChangeVar.lean](Papers/arxiv_2210_17413/PrincipalValueChangeVar.lean): 1D Cauchy principal value change-of-variable formula.
- [PDESolution.lean](Papers/arxiv_2210_17413/PDESolution.lean): parameter differentiation under Cauchy principal value integrals.
- [SpacetimeFourier.lean](Papers/arxiv_2210_17413/SpacetimeFourier.lean): spacetime Fourier inversion and linear-phase parametric integral smoothness.
- [HomogeneousSolution.lean](Papers/arxiv_2210_17413/HomogeneousSolution.lean): $C^\infty$ smoothness and $(\Delta_t - \Delta_x + m^2) u^a = 0$.
- [ParticularKernel.lean](Papers/arxiv_2210_17413/ParticularKernel.lean): far/near shell decomposition of $u^f$ and weighted $C^1$ Schwartz kernel bounds.
- [ParticularSolution.lean](Papers/arxiv_2210_17413/ParticularSolution.lean): principal-value decomposition $u^f = (2\pi)^{-d-n}(u^f_{\mathrm{far}} + u^f_{\mathrm{near}})$.
- [ParticularSolutionSmoothness.lean](Papers/arxiv_2210_17413/ParticularSolutionSmoothness.lean): $C^\infty$ regularity of $u^f$.
- [ParticularSolutionPDE.lean](Papers/arxiv_2210_17413/ParticularSolutionPDE.lean): proof that $(\Delta_t - \Delta_x + m^2) u^f = f$.
- [StationaryPhase.lean](Papers/arxiv_2210_17413/StationaryPhase.lean): polynomial derivative bounds (`HasPolyDerivativeBound`) and Lemma 1–Lemma 2 rapid decay.
- [StationaryPhaseAsymp.lean](Papers/arxiv_2210_17413/StationaryPhaseAsymp.lean): Lemma 3 1D principal-value oscillatory asymptotics.
- [HessianInvariants.lean](Papers/arxiv_2210_17413/HessianInvariants.lean): Riesz Hessian operators, determinants, and eigenvalue signatures.
- [QuadraticPhase1D.lean](Papers/arxiv_2210_17413/QuadraticPhase1D.lean): 1D quadratic stationary phase factors and Hadamard division bounds.
- [RegularStationaryPhase.lean](Papers/arxiv_2210_17413/RegularStationaryPhase.lean): 1D quadratic stationary phase asymptotics.
- [MultidimStationaryPhase.lean](Papers/arxiv_2210_17413/MultidimStationaryPhase.lean): diagonal and general nondegenerate quadratic stationary phase asymptotics.
- [MorseStationaryPhase.lean](Papers/arxiv_2210_17413/MorseStationaryPhase.lean): general multidimensional regular stationary phase via the local Morse lemma.
- [PVStationaryPhaseAux.lean](Papers/arxiv_2210_17413/PVStationaryPhaseAux.lean): parity reflection, cutoff multiplication, and $x'$-integrated 1D principal-value estimates.
- [PVStationaryPhase.lean](Papers/arxiv_2210_17413/PVStationaryPhase.lean): Lemma 4 multidimensional principal-value stationary phase with sharp $O(s^{-(n+1)/2})$ remainder.
- [PVStationaryPhaseAt.lean](Papers/arxiv_2210_17413/PVStationaryPhaseAt.lean): shifted-origin and printed $O(s^{(n+1)/2})$ corollaries of Lemma 4.
- [SphereChart.lean](Papers/arxiv_2210_17413/SphereChart.lean): orthogonal sphere graph charts, $n = 1$ / $n \ge 2$ sphere integration, and smooth sphere partitions of unity.
- [PhaseHessian.lean](Papers/arxiv_2210_17413/PhaseHessian.lean): critical points $\xi_\pm$, phase values, Hessian determinants, and signatures of $\Phi(\xi, \sigma; \theta, w)$.
- [ChartAsymptotics.lean](Papers/arxiv_2210_17413/ChartAsymptotics.lean): far-shell timelike decay and local chart principal-value representation of $u^f$.
- [ChartPartition.lean](Papers/arxiv_2210_17413/ChartPartition.lean): finite partition of unity decomposition and away-from-poles decay of $u^f$.
- [ParticularPoleAsymptotics.lean](Papers/arxiv_2210_17413/ParticularPoleAsymptotics.lean): pole-chart stationary-phase asymptotics around $\pm w$ for $u^f$.
- [ParticularAsymptotics.lean](Papers/arxiv_2210_17413/ParticularAsymptotics.lean): full timelike asymptotic expansion `particularSolution_timelike_asymp`.
- [HomogeneousAsymptotics.lean](Papers/arxiv_2210_17413/HomogeneousAsymptotics.lean): full timelike asymptotic expansion `homogeneousSolution_timelike_asymp`.
- [BoundaryRegularity.lean](Papers/arxiv_2210_17413/BoundaryRegularity.lean): mass-shell reconstruction operators `densityFromAsympPlus`/`Minus` and $\mathcal{S}(B^d \times S^{n-1})$ regularity.
- [TimelikeAsymptotics.lean](Papers/arxiv_2210_17413/TimelikeAsymptotics.lean): Theorem 1, antipodal identities, amplitude uniqueness, Theorem 2, and joint non-vacuity witness.
- [CharacteristicDecay.lean](Papers/arxiv_2210_17413/CharacteristicDecay.lean): rapid decay along characteristic rays, $n = 1$ Klein–Gordon–Fock Cauchy specialization, unscaled-density counterexample, and non-vacuity witness.
