# Flat Map of a Sphere via Stress Minimization (`arXiv:2204.02798v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Flat Map of a Sphere via Stress Minimization*
- **Author(s)**: Robert Vanderbei
- **Copyright**: Copyright © 2022 Robert Vanderbei (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.02798 (`arXiv:2204.02798v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers the mathematical definitions, 3D axisymmetric surface-of-revolution geometry, variational derivation, homogeneous series and Laurent recurrence analysis, ordinary differential equation integration, global optimality and uniqueness proofs, convexity/monotonicity/rescaling properties, and symbolic trigonometric and complex-logarithmic identities of `arXiv:2204.02798v1` (`MinStressFlatMap.tex`), proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Module Overview

- **[`Papers/arxiv_2204_02798.lean`](Papers/arxiv_2204_02798/)**: Top-level module re-exporting all six formalization modules.
- **[`StressFunctional.lean`](Papers/arxiv_2204_02798/StressFunctional.lean)**:
  - Colatitude domain `northernInterval` ($[0, \pi/2]$), unit-sphere meridian curve `meridianPoint`, and meridian unit-speed identity (`meridianPoint_norm_sq`, `meridianPoint_speed_sq`).
  - 3D axisymmetric surface-of-revolution grounding (`unstretchedSphereMap`, `stretchedSphereMap`, `flattenedDiskMap`, `ggvFlattenedMap`), first fundamental form (`firstFundForm_stretchedSphereMap_zero_zero`, `firstFundForm_stretchedSphereMap_one_one`, `firstFundForm_unstretchedSphereMap`), and equivalence with the 2D Hausdorff surface integral over the northern hemisphere (`stress2D_eq_surfaceIntegral_northernHemisphere`).
  - Tangential stress `tangentialStress` ($\sigma(\theta) = \sqrt{f'(\theta)^2 + g'(\theta)^2} - 1$), continuous circumferential stretch ratio `radialRatio` and hoop stress `circumferentialStress` ($\rho(\theta) = f(\theta)/\sin\theta - 1$ extended by $f'(0) - 1$ at $\theta = 0$).
  - General two-component stress functional `stress2D`, flattened-disk stress functional `flatStress` ($S(f)$), admissible space `IsAdmissibleProfile`, GGV linear profile `ggvProfile`, continuity and integrability of the stress integrand, nonnegativity `flatStress_nonneg`, reduction `stress2D_zero_eq_flatStress`, zero benchmark `flatStress_zero`, sphere-radius scaling (`sphereMapOfRadius`, `flatStress_rescaled_sphere`), and formal disproofs for the compiled errata at $f(0) = 1$ (`not_intervalIntegrable_stress2DIntegrand_of_map_zero_eq_one`, `not_eulerLagrangeODE_of_map_zero_eq_one`, `exists_smooth_monotone_map_zero_eq_one`) and $f(\theta) = c\sqrt{\theta}$ (`tendsto_circumferentialStress_sqrt`, `intervalIntegrable_flatStressIntegrand_sqrt`, `not_isAdmissibleProfile_sqrt`).
- **[`FirstVariation.lean`](Papers/arxiv_2204_02798/FirstVariation.lean)**:
  - Exact quadratic perturbation identity `flatStress_add_smul` for $S(f + \varepsilon\,\delta f)$, two-integral first variation `firstVariation_eq_four_pi_mul_add`, and Gâteaux derivative limit `tendsto_firstVariation`.
  - Integration by parts `firstVariation_eq_ibp` reducing the first variation to the boundary term at $\theta = \pi/2$ and the Euler–Lagrange residual integral.
  - Fundamental Lemma of Calculus of Variations on $[0, \pi/2]$ (`fundamental_lemma_northernInterval`), full equivalence `firstVariation_eq_zero_iff_satisfiesEulerLagrangeBVP` with `SatisfiesEulerLagrangeBVP`, and non-vacuity witnesses (`secondVariationForm_ggvProfile_pos`, `firstVariation_zero_ggvProfile_neg`).
- **[`HomogeneousSeries.lean`](Papers/arxiv_2204_02798/HomogeneousSeries.lean)**:
  - Product substitution $f = \gamma g$ (`product_ode_expansion`) and homogeneous ODE transformation $\gamma(\theta) = \beta(\sin\theta)$ (`beta_sin_homogeneous_ode`, `beta_sin_homogeneous_ode_eq_betaOdeLhs`).
  - Regular power-series coefficients `regularBetaCoeff`, closed form `regularBeta` ($\beta_{\mathrm{reg}}(x) = 2x / (1 + \sqrt{1 - x^2})$), power-series convergence `regularBeta_hasSum`, and ODE verification `regularBeta_homogeneous_ode`.
  - Two-sided Laurent recurrence `laurentRecurrenceCoeff`, finite and infinite Laurent series operator identities (`betaOdeLhs_zpow`, `betaOdeLhs_finset_sum`, `betaOdeLhs_laurentSeries`), full coefficient classification `laurentRecurrence_eq_zero_of_zero_one` ($a_j = 0$ for all $j \ne -1$ when $a_0 = a_1 = 0$) yielding `singularBeta` ($\beta_{\mathrm{sing}}(x) = 1/x$), Laurent bridges (`betaOdeLhs_regularBeta_via_laurentSeries`, `betaOdeLhs_singularBeta_via_laurentSeries`), and verification of the $j = -1$ arithmetic typo (`laurentRecurrenceCoeff_neg_one_rhs_ne`).
- **[`DifferentialEquation.lean`](Papers/arxiv_2204_02798/DifferentialEquation.lean)**:
  - Verification that the GGV linear profile does not solve the Euler–Lagrange ODE (`ggvProfile_ode_lhs`, `ggvProfile_not_ode_solution`).
  - Product reduction via $\gamma(\theta) = 1/\sin\theta$ (`singularHomogeneousProfile_product_ode`) and $g(\theta) = \sin(\theta) f(\theta)$ (`sin_mul_ode_iff`), integrating-factor identity for $(h(\theta)/\sin\theta)'$ (`hasDerivAt_div_sin_sub_log_of_firstOrderOde`, `eq_optimalFirstDeriv_of_firstOrderOde`), and explicit $u = \cos\theta + 1$ integration (`integral_log_cos_add_one_mul_sin_eq_neg_integral`, `integral_log_cos_add_one_mul_sin`, `integral_optimalFirstDeriv`).
  - Closed-form optimal radial profile `optimalProfile` ($f^*$), analyticity and $C^\infty$ regularity across $\theta = 0$ (`analyticAt_optimalProfile`, `contDiffOn_top_optimalProfile`, `isAdmissibleProfile_optimalProfile`), boundary/derivative values (`derivWithin_optimalProfile_zero`, `optimalProfile_half_pi`, `derivWithin_optimalProfile_half_pi`), and existence and uniqueness of the BVP solution (`optimalProfile_satisfies_ode`, `eq_optimalProfile_of_satisfies_ode`).
- **[`GlobalOptimality.lean`](Papers/arxiv_2204_02798/GlobalOptimality.lean)**:
  - Second central difference quotient identity `secondCentralDifference_eq` and nonnegativity of the second variation limit `secondVariation_limit_nonneg`.
  - Exact coercivity identity `flatStress_eq_optimalProfile_add`, global minimality and strict uniqueness for both `flatStress` (`flatStress_optimalProfile_le`, `flatStress_eq_optimalProfile_iff`, `eq_optimalProfile_of_firstVariation_eq_zero`) and `stress2D` among nondecreasing profiles (`stress2D_optimalProfile_le`, `stress2D_optimalProfile_iff`), and strict improvement over GGV (`flatStress_optimalProfile_lt_ggvProfile`, `stress2D_optimalProfile_lt_ggvProfile`).
  - Positivity (`optimalProfile_pos`), strict radial monotonicity (`derivWithin_optimalProfile_pos`, `derivWithin_optimalProfile_lt_one`), strict second-derivative positivity and strict convexity (`secondDeriv_optimalProfile_pos`, `strictConvexOn_optimalProfile`), unit-disk rescaling (`rescaledOptimalProfile`, `rescaledOptimalProfile_eq_one_at_half_pi`), numerical bounds and rounding certificate (`two_mul_log_two_bounds`, `two_mul_log_two_ne_erratum`), and pointwise/stress comparison against both GGV (`optimalProfile_lt_ggvProfile`) and the equator-matched linear secant `rescaledGGVProfile` (`optimalProfile_lt_rescaledGGVProfile`, `flatStress_optimalProfile_lt_rescaledGGVProfile`).
- **[`SymbolicForms.lean`](Papers/arxiv_2204_02798/SymbolicForms.lean)**:
  - Equivalence and regularity on $(0, \pi/2]$ together with genuine $\theta \to 0^+$ right-hand limits for the Mathematica trigonometric form (`mathematicaProfile`, `optimalProfile_eq_mathematicaProfile`, `tendsto_mathematicaProfile_nhdsWithin_zero`) and the Matlab complex-logarithmic form (`matlabComplexProfile`, `optimalProfile_eq_matlabComplexProfile`, `optimalProfile_eq_matlabComplexProfile_re`, `tendsto_matlabComplexProfile_nhdsWithin_zero`).

## Formalization Notes

Minor typographical and numerical discrepancies in the source preprint (`arXiv:2204.02798v1`) are documented in [Formalization Notes](#formalization-notes).

This document records minor mathematical and typographical discrepancies between the compiled LaTeX source (`MinStressFlatMap.tex`, `arXiv:2204.02798v1`) and the formalized Lean 4 statements.

### 1. North-Pole Boundary Condition Typo (`MinStressFlatMap.tex:268`, Section 3)

- **Source text**: Line 268 states that $f, g \in C^2[0, \pi/2]$ satisfy *"with $f(0) = 1$, $g(\pi/2) = 0$"* and $f'(\theta) \ge 0$, $g'(\theta) \le 0$.
- **Disproof & repair**: Under all of those standing hypotheses, $f(0) = 1$ causes the circumferential stretch ratio $\rho(\theta) = f(\theta)/\sin\theta - 1$ to diverge like $1/\theta$ as $\theta \to 0^+$, so $(\sigma(\theta)^2 + \rho(\theta)^2) 2\pi \sin\theta \sim 2\pi/\theta$ fails to be integrable on $[0, \pi/2]$ (`not_intervalIntegrable_stress2DIntegrand_of_map_zero_eq_one`, `not_intervalIntegrable_flatStressIntegrand_of_map_zero_eq_one`, `lintegral_stress2DIntegrand_eq_top_of_map_zero_eq_one`, `lintegral_flatStressIntegrand_eq_top_of_map_zero_eq_one`, with non-vacuity witness `exists_smooth_monotone_map_zero_eq_one` in [`StressFunctional.lean`](Papers/arxiv_2204_02798/StressFunctional.lean)) and violates the Euler–Lagrange ODE at $\theta = 0$ (`not_eulerLagrangeODE_of_map_zero_eq_one`). As depicted in Figure 3 and stated consistently throughout the remainder of the paper (lines 322, 399, and Eq. (2) at line 496: $f(0) = 0$), the north-pole boundary condition is $f(0) = 0$.
- **Lean formalization**: `IsAdmissibleProfile` in [`StressFunctional.lean`](Papers/arxiv_2204_02798/StressFunctional.lean) and `SatisfiesEulerLagrangeBVP` in [`FirstVariation.lean`](Papers/arxiv_2204_02798/FirstVariation.lean) enforce $f(0) = 0$.

### 2. Stress Integrability of $f(\theta) = c\sqrt{\theta}$ (`MinStressFlatMap.tex:326-329`, Section 3)

- **Source text**: Lines 326–329 state: *"Of course, we could consider the case where $f(\theta) \approx c \; \sqrt{\theta}$. In that case, the function $\rho(\theta)$ goes to infinity as $\theta$ tends to zero and hence the stress associated with such a choice of $f$ is infinite."*
- **Disproof & mathematical clarification**: For $f(\theta) = c\sqrt{\theta}$ ($c > 0$), $\rho(\theta) \to +\infty$ as $\theta \to 0^+$ indeed holds (`tendsto_circumferentialStress_sqrt` in [`StressFunctional.lean`](Papers/arxiv_2204_02798/StressFunctional.lean)), yet the spherical area-element weight $2\pi \sin\theta \sim 2\pi\theta$ cancels the $1/\theta$ blow-up of both $\sigma(\theta)^2 \sim c^2/(4\theta)$ and $\rho(\theta)^2 \sim c^2/\theta$. Consequently, the stress integrand is uniformly bounded on $(0, \pi/2]$ and Lebesgue integrable on $[0, \pi/2]$ with finite total stress (`intervalIntegrable_flatStressIntegrand_sqrt`, `intervalIntegrable_stress2DIntegrand_sqrt`, `lintegral_flatStressIntegrand_sqrt_lt_top`, `lintegral_stress2DIntegrand_sqrt_lt_top`). The actual reason $f(\theta) = c\sqrt{\theta}$ ($c \ne 0$) is excluded from the optimization domain is that it fails to be differentiable (hence fails $C^2$ regularity) at $\theta = 0$ (`not_differentiableWithinAt_sqrt_zero`, `not_isAdmissibleProfile_sqrt`).

### 3. Laurent Recurrence Index Arithmetic at $j = -1$ (`MinStressFlatMap.tex:683`, Section 4.2)

- **Source text**: Line 683 states: *"because the equation relating them is $(-1+1)a_{-1} = (-1-3)a_{-3}$ which tells us that $a_{-3} = 0$ no matter what value we assign to $a_{-1}$."*
- **Formalization note**: Substituting $j = -1$ into the paper's recurrence $(j+1)a_j = (j-2)a_{j-2}$ (`MinStressFlatMap.tex:676`) yields $(-1+1)a_{-1} = (-1-2)a_{-3} = -3a_{-3}$ rather than $(-1-3)a_{-3} = -4a_{-3}$. Both equations still force $a_{-3} = 0$.
- **Lean formalization**: `laurentRecurrenceCoeff_neg_one_iff`, `laurentRecurrenceCoeff_neg_one_rhs_ne`, and `laurentRecurrence_neg_three_eq_zero` in [`HomogeneousSeries.lean`](Papers/arxiv_2204_02798/HomogeneousSeries.lean) formalize the exact recurrence at $j = -1$, certify $(-1 - 2) \ne (-1 - 3)$, and prove $a_{-3} = 0$.

### 4. Numerical Rounding of $2 \log 2$ (`MinStressFlatMap.tex:878`, Section 4.2)

- **Source text**: Line 878 states *"$f(\pi/2) = 2 \log(2) \approx 1.3868$"*.
- **Formalization note**: Since $\log(2) \approx 0.69314718$, $2 \log(2) \approx 1.38629436$, which rounds to $1.3863$ rather than $1.3868$.
- **Lean formalization**: `optimalProfile_half_pi` in [`DifferentialEquation.lean`](Papers/arxiv_2204_02798/DifferentialEquation.lean) proves the exact equality `optimalProfile (Real.pi / 2) = 2 * Real.log 2`, and `two_mul_log_two_bounds`, `two_mul_log_two_ne_erratum`, and `optimalProfile_half_pi_ne_erratum` in [`GlobalOptimality.lean`](Papers/arxiv_2204_02798/GlobalOptimality.lean) certify $1.3862 < 2 \log 2 < 1.3864$ and $2 \log 2 \ne 13868 / 10000$.
