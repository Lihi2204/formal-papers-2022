# On the structure of weak solutions to the Riemann problem for degenerate nonlinear diffusion equation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author**: Evgeny Yu. Panov
- **Source**: `arXiv:2210.16546v1` ([https://arxiv.org/abs/2210.16546](https://arxiv.org/abs/2210.16546))
- **Namespace**: `Papers.arxiv_2210_16546`
- **Axioms**: Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)

## Scope & Overview

This directory contains a complete Lean 4 formalization of `arXiv:2210.16546v1` under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with one minor additive normalization
note in Remark 1 (`main.tex`, line 172) documented in `## Formalization Notes`.

The paper studies self-similar weak solutions $u(t, x) = v(\xi)$, $\xi = x / \sqrt{t}$, to the
Riemann problem for the degenerate nonlinear diffusion equation
$$u_t = (a^2(u) u_x)_x = A(u)_{xx}, \quad A'(u) = a^2(u) \ge 0,$$
with initial data $u(0, x) = u_-$ for $x < 0$ and $u_+$ for $x > 0$ ($u_- < u_+$):

1. **Parabolic scaling, Rankine-Hugoniot conditions, and error function (`Defs.lean`)**:
   Invariance of $\xi = x / \sqrt{t}$ under $(t, x) \mapsto (\lambda^2 t, \lambda x)$
   ($\lambda > 0$), the Rankine-Hugoniot conditions $[A(u)] = 0$ and $[u] x'(t) + [A(u)_x] = 0$
   (Eq. (2)), and the heat error function
   $$F(\xi) = \frac{1}{2\sqrt{\pi}} \int_{-\infty}^{\xi} e^{-s^2 / 4}\,ds$$
   connected to the canonical Gaussian cumulative distribution function `cdf (gaussianReal 0 2)`
   and `TauCeti.Real.erf`, together with its derivatives $F'(\xi) = \frac{1}{2\sqrt{\pi}} e^{-\xi^2/4}$,
   $F''(\xi) = -(\xi / 2) F'(\xi)$, limits $F(-\infty) = 0$, $F(+\infty) = 1$, strict
   monotonicity, $1$-Lipschitz bound, and the self-similar heat ODE $a^2 v'' = -\xi v' / 2$.
2. **Multi-phase self-similar profile and discrete phase entropy (`PhaseProfile.lean`)**:
   For piecewise constant diffusion $a(u) = a_k > 0$ on $(u_k, u_{k+1})$ ($k = 0, \dots, n$), the
   piecewise smooth self-similar profile (Eq. (4)) solving $a_k^2 v_k'' = -\xi v_k'/2$ with
   asymptotic Riemann limits $u_-, u_+$, continuity at $\xi_k$, reduction of $[(A \circ v)'] = 0$
   at weak discontinuities $\xi = \xi_k$ to the nonlinear flux-balance system (Eq. (5)), the
   discrete entropy function
   $$E(\bar\xi) = -\sum_{k=0}^{n} a_k^2 (u_{k+1} - u_k) \ln\bigl(F(\xi_{k+1}/a_k) - F(\xi_k/a_k)\bigr)$$
   (Eq. (6)) on the convex open domain $\Omega = \{\xi_1 < \cdots < \xi_n\}$, negativity of
   every logarithmic increment (Eq. (7)), and the equivalence between system (5) and
   the critical-point condition $\nabla E(\bar\xi) = 0$.
3. **Lemma 1 — Compactness of entropy sublevel sets and existence (`EntropyCompactness.lean`)**:
   Uniform lower bounds $F(\xi_{k+1}/a_k) - F(\xi_k/a_k) \ge \delta$ (Eq. (8)) and
   $\xi_{k+1} - \xi_k \ge a_k \delta$ on sublevel sets $L_c = \{\bar\xi \in \Omega \mid E(\bar\xi) \le c\}$,
   tail bounds forcing $\bar\xi \in [-r, r]^n$, compactness of $L_c$ (Lemma 1), and
   existence of a global minimizer of $E(\bar\xi)$ on $\Omega$ solving system (5).
4. **Lemma 2 — Strict convexity and uniqueness (`EntropyConvexity.lean`)**:
   Positive definiteness of the scaled Hessian $Q = (F(x) - F(y))^2 D^2 P(x, y)$ of
   $P(x, y) = -\ln(F(x) - F(y))$ on $\{x > y\}$ via Cauchy's Mean Value Theorem and the decomposition
   $Q = R_1 + F'(x) F'(y) R_2$, strict convexity of $P(x, y)$ (Lemma 2) and of the boundary
   terms $-\ln F(x)$ and $-\ln(1 - F(y))$, strict convexity of $E(\bar\xi)$ on $\Omega$, and
   uniqueness of both the global entropy minimizer and the solution to system (5).
5. **Degenerate diffusion phases and Stefan jump relations (`DegenerateEntropy.lean`)**:
   Boundary degeneration ($a_0 = 0$ or $a_n = 0$), inner interval degeneration ($a_k = 0$ for
   $0 < k < n$) with merged strong discontinuity $\xi_k = \xi_{k+1}$, automatic satisfaction of
   $[A(u)] = 0$, the Stefan-type Rankine-Hugoniot relations replacing the corresponding equations
   in Eq. (5), and the general entropy function (Eq. (9)) with quadratic terms
   $(u_{k+1} - u_k) \xi_k^2 / 4$ on degenerate intervals, its strict convexity, compact sublevel
   sets, and unique global minimizer on `degeneratePhaseDomain`.
6. **Constrained optimality and unique solvability of the degenerate system (`DegenerateOptimality.lean`)**:
   Fréchet and constrained directional derivatives of `degenerateEntropy`, exact first-order
   optimality characterization on `degenerateTangentSubspace`, unique solvability for the
   boundary-degenerate system ($\nabla E = 0$), full equivalence between global entropy
   minimization and the $(n - l)$-equation degenerate Stefan / flux-balance system
   (`degenerateStefanSystem`), unique solvability of that system under $a_{k+1} \neq a_k$, and an
   inner-degenerate 3-phase benchmark ($a = (1, 0, 1)$).
7. **Remark 1 — Rescaled entropy, continuous variational functional, and Euler-Lagrange equation (`VariationalLimit.lean`)**:
   The rescaled discrete entropy $E_1(\bar\xi)$ (Eq. (10)), the difference-quotient
   continuum limit, the normalized logarithmic identity
   $\ln(F'(\xi/a)\xi') = -\xi^2 / (4a^2) + \ln \xi' - \ln(2\sqrt{\pi})$ (with counterexample to
   the unnormalized line-172 display; see `## Formalization Notes`), the exact integral relation between the raw
   limit functional (`main.tex`, line 168) and the continuous variational functional
   $$J(\xi) = -\int_{u_-}^{u_+} (a(u))^2 \ln(\xi'(u))\,du +
     \frac{1}{4} \int_{u_-}^{u_+} (\xi(u))^2\,du$$
   (Eq. (11)), strict convexity of $J(\xi)$ on admissible $C^1$ strictly increasing functions,
   the integrated first variation via FTC and bidirectional equivalence between stationarity of
   $J(\xi)$ and the Euler-Lagrange equation $\xi(u)/2 + ((a(u))^2/\xi'(u))' = 0$ (Eq. (12)),
   its transformation under $u'(\xi) = 1 / \xi'(u)$ into the self-similar diffusion ODE
   $(a^2 u')' = -\xi u' / 2$, and concrete non-vacuity benchmarks.

## Source-to-Lean Mapping

| Paper Item (`main.tex`) | Lean Module | Main Declarations |
|:--- |:--- |:--- |
| Equations (1)–(3), error function $F(\xi)$ (lines 30–52) | `Papers/arxiv_2210_16546/Defs.lean` | `parabolicScale`, `selfSimilarVar`, `selfSimilarVar_parabolicScale`, `rankineHugoniotJump`, `spacetime_rankineHugoniot_iff_selfSimilar`, `riemannInitialData`, `heatError`, `heatError_eq_cdf_gaussianReal`, `heatError_eq_erf`, `hasDerivAt_heatError`, `deriv2_heatError`, `tendsto_heatError_atBot`, `tendsto_heatError_atTop`, `selfSimilar_heat_ode_of_affine_heatError` |
| Equations (4)–(7) (lines 53–72) | `Papers/arxiv_2210_16546/PhaseProfile.lean` | `orderedPhaseDomain`, `convex_orderedPhaseDomain`, `isOpen_orderedPhaseDomain`, `phaseBranchProfile`, `phaseBranchProfile_satisfies_selfSimilar_heat_ode`, `tendsto_phaseBranchProfile_zero_atBot`, `tendsto_phaseBranchProfile_last_atTop`, `nondegenerateFluxBalance`, `flux_deriv_continuity_iff_nondegenerateFluxBalance`, `phaseEntropy`, `log_phaseErfDiff_lt_zero`, `phaseEntropy_pos`, `hasFDerivAt_phaseEntropy`, `fderiv_phaseEntropy_eq_zero_iff` |
| Equation (8), Lemma 1 (lines 73–99) | `Papers/arxiv_2210_16546/EntropyCompactness.lean` | `minPhaseWeight`, `entropySublevelDelta`, `entropySublevel_phaseErfDiff_ge`, `entropySublevel_coord_gap_ge`, `exists_entropySublevel_coord_bound`, `compactPhaseBox`, `isCompact_phaseEntropy_sublevel`, `exists_isMinOn_phaseEntropy`, `exists_nondegenerateFluxBalance` |
| Lemma 2 (lines 100–132) | `Papers/arxiv_2210_16546/EntropyConvexity.lean` | `upperHalfPlane`, `logErfDiff`, `hessianScaledQ11`, `hessianScaledQ22`, `hessianScaledQ12`, `exists_cauchy_mean_value_heatError`, `hessianScaledQuadraticForm_pos`, `strictConvexOn_logErfDiff`, `strictConvexOn_neg_log_heatError`, `strictConvexOn_neg_log_one_sub_heatError`, `strictConvexOn_phaseEntropy`, `existsUnique_isMinOn_phaseEntropy`, `existsUnique_nondegenerateFluxBalance` |
| Degenerate phases $a_k = 0$, Stefan relations, Equation (9) (lines 134–160) | `Papers/arxiv_2210_16546/DegenerateEntropy.lean` | `flux_jump_zero_of_degenerate_interval`, `leftBoundaryStefanJump`, `rightBoundaryStefanJump`, `innerDegenerateStefanJump`, `degeneratePhaseCoord`, `degenerateEntropy`, `degeneratePhaseDomain`, `strictConvexOn_degenerateEntropy`, `isCompact_degenerateEntropy_sublevel`, `existsUnique_isMinOn_degenerateEntropy`, `degenerateEntropyPartial`, `mergedInnerEntropyPartial` |
| Degenerate critical-point optimality and $(n - l)$-equation system (lines 134–160) | `Papers/arxiv_2210_16546/DegenerateOptimality.lean` | `hasFDerivAt_degenerateEntropy`, `hasFDerivAt_degenerateEntropy_of_inner_pos`, `fderiv_degenerateEntropy_eq_zero_iff`, `hasDerivAt_degenerateEntropy_mergedCoordDir`, `degenerateTangentSubspace`, `isMinOn_degenerateEntropy_iff_tangent_zero`, `existsUnique_degenerateEntropyPartial_zero_of_inner_pos`, `degenerateStefanSystem`, `isMinOn_degenerateEntropy_iff_degenerateStefanSystem`, `existsUnique_degenerateStefanSystem`, `threePhaseInnerDegenerate_existsUnique_solution` |
| Remark 1, Equations (10)–(12) (lines 161–188) & benchmarks | `Papers/arxiv_2210_16546/VariationalLimit.lean` | `rescaledEntropy`, `rescaledEntropy_eq_degenerateEntropy_add_const`, `isMinOn_rescaledEntropy_iff`, `tendsto_heatError_diff_quotient`, `log_deriv_heatError_mul_eq`, `log_deriv_heatError_mul_literal_counterexample`, `rawVariationalFunctional`, `variationalFunctional`, `rawVariationalFunctional_eq_variationalFunctional_add_const`, `strictConvex_variationalLagrangian`, `strictConvex_variationalFunctional`, `hasDerivAt_variationalFunctional_perturbation`, `hasDerivAt_variationalFunctional_eq_eulerLagrange_integral`, `hasDerivAt_variationalFunctional_zero_of_eulerLagrangeEquation`, `eulerLagrangeEquation_of_firstVariation_zero`, `eulerLagrangeEquation`, `eulerLagrangeEquation_iff_selfSimilar_diffusion_ode`, `threePhase_existsUnique_solution`, `threePhaseBoundaryDegenerate_existsUnique_solution`, `variationalFunctional_strictConvex_benchmark` |

## Formalization Notes

1. **Omitted normalization constant $-\ln(2\sqrt{\pi})$ in Remark 1 (`main.tex`, line 172; related shorthand at line 117, `arXiv:2210.16546v1`)**
   - **Compiled source statement**: On line 51, the error function is defined as
     $$F(\xi) = \frac{1}{2\sqrt{\pi}} \int_{-\infty}^{\xi} e^{-s^2/4}\,ds,$$
     whose derivative is $F'(s) = \frac{1}{2\sqrt{\pi}} e^{-s^2/4}$ (as also written on line 88). In Remark 1 (line 172), the paper states
     $$\ln\bigl(F'(\xi(u)/a(u))\,\xi'(u)\bigr) = \ln F'(\xi(u)/a(u)) + \ln\xi'(u) = -\frac{(\xi(u))^2}{4a^2(u)} + \ln\xi'(u),$$
     which drops the constant $-\ln(2\sqrt{\pi}) \neq 0$ (matching the line-117 shorthand $F'(x) = e^{-x^2/4}$ in the proof of Lemma 2, where the factor $\frac{1}{2\sqrt{\pi}}$ cancels in the ratio $F''/F' = -x/2$).
   - **Formal counterexample (standard Lean axioms)**: `Papers.arxiv_2210_16546.log_deriv_heatError_mul_literal_counterexample` (`Papers/arxiv_2210_16546/VariationalLimit.lean`) proves that at $a = 1$, $\xi = 0$, $\xi' = 1$,
     $$\ln\bigl(F'(0 / 1) \cdot 1\bigr) = -\ln(2\sqrt{\pi}) \neq 0 = -\frac{0^2}{4 \cdot 1^2} + \ln 1.$$
   - **Repair and downstream impact**: `Papers.arxiv_2210_16546.log_deriv_heatError_mul_eq` and `Papers.arxiv_2210_16546.neg_sq_mul_log_deriv_heatError_mul_eq` establish the exact normalized identity with $-\ln(2\sqrt{\pi})$ restored, and `Papers.arxiv_2210_16546.rawVariationalFunctional_eq_variationalFunctional_add_const` proves that the raw continuum functional (`main.tex`, line 168) equals the simplified functional $J(\xi)$ (Eq. (11), line 176) plus the $\xi$-independent constant $\ln(2\sqrt{\pi}) \int_{u_-}^{u_+} a(u)^2\,du$. Because this difference does not depend on $\xi$, strict convexity, minimizers, and the Euler-Lagrange equation (12) are completely unaffected.

## Source & Attribution

- **Title**: On the structure of weak solutions to the Riemann problem for degenerate nonlinear diffusion equation
- **Author**: Evgeny Yu. Panov
- **Source**: `arXiv:2210.16546v1` ([https://arxiv.org/abs/2210.16546](https://arxiv.org/abs/2210.16546))
- **Copyright**: Copyright © 2022 Evgeny Yu. Panov, retained under the Creative Commons Attribution 4.0 International License.
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/), full legal code at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: The original work is provided on an "as-is" basis, without warranties or conditions of any kind, as set forth in Section 5 of the CC BY 4.0 license ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2210_16546/`, `Papers/arxiv_2210_16546.lean`, and the accompanying documentation files `README.md` are an AI-generated formalization adapted from the source preprint `arXiv:2210.16546v1`.
- **Non-Endorsement Notice**: Nothing in this formalization constitutes or implies endorsement by the original author or licensor.
