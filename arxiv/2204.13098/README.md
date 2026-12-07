# Formalization of *A new instability in clustering dark energy?* (`arXiv:2204.13098v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

See `## Formalization Notes` for details of the repaired rescaling-exponent slip in
Section 4 (`main.tex:406`).

This file records verified mathematical discrepancies in the compiled LaTeX source
`main.tex` (`arXiv:2204.13098v1`) together with formal
counterexamples and repairs proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

### 1. Sign of the Rescaling Exponent in the $c_s^2 = 0$ Scale-Invariance Formula

- **Location**: Section 4, `main.tex:406`
  (`arXiv:2204.13098v1`).
- **Source statement**: After correctly stating the power-law rescaling symmetry
  $\Psi \to \lambda^2 \Psi$, $\pi \to \lambda \pi$, $\tau \to \lambda^{-1}\tau$ for
  $\mathcal{H} \propto \tau^{-1}$ and $c_s^2 = 0$, the text writes for a time-independent
  potential $\Psi$ that a solution $\pi(\tau; \Psi)$ generates new solutions
  $$\pi(\tau; \lambda^2 \Psi) = \lambda^{-1} \pi(\lambda \tau; \Psi).$$
- **Note**: Substituting $\tau_{\text{old}} = \lambda \tau$ and
  $\pi_{\text{new}}(\tau) = \lambda \pi_{\text{old}}(\tau_{\text{old}})$ gives a positive
  prefactor $\lambda$ rather than $\lambda^{-1}$:
  $$\pi(\tau; \lambda^2 \Psi) = \lambda\,\pi(\lambda \tau; \Psi).$$
  The negative prefactor $\lambda^{-1}$ fails already on the paper's own linear matter-domination
  solution $\pi(\tau; \Psi_0) = \frac{1}{3}\Psi_0 \tau$ ($\mathcal{H}(\tau) = 2/\tau$):
  $\lambda^{-1}\pi(\lambda\tau; \Psi_0) = \frac{1}{3}\Psi_0\tau$, which solves the equation for
  $\Psi_0$ rather than $\lambda^2 \Psi_0$, whereas
  $\lambda\pi(\lambda\tau; \Psi_0) = \frac{1}{3}(\lambda^2\Psi_0)\tau$ solves the equation for
  $\lambda^2\Psi_0$.
- **Counterexample**: `Papers.arxiv_2204_13098.errata_scaleInvariance_negExponent_counterexample`
  in `Papers/arxiv_2204_13098/FieldEquations.lean` proves (with $w = -9/10$, $p = 2$, $\Psi_0 = 1$,
  $\lambda = 2$ at $(\tau, x) = (1, 0)$) that $\tau \mapsto \lambda^{-1}\pi(\lambda\tau, x)$ does
  not satisfy the $c_s^2 = 0$ PDE sourced by $\lambda^2 \Psi_0$, whereas
  $\tau \mapsto \lambda\pi(\lambda\tau, x)$ does.
- **Repair & downstream impact**: `Papers.arxiv_2204_13098.solvesSecondOrderKessence_zeroCs_scaleInvariant`,
  `Papers.arxiv_2204_13098.solvesSecondOrderKessence_zeroCs_scaleInvariant_timeIndep`, and
  `Papers.arxiv_2204_13098.zeroCs_scaleInvariant_blowupTime` formalize the repaired rescaling
  $\pi(\tau; \lambda^2\Psi) = \lambda \pi(\lambda\tau; \Psi)$ and confirm that the downstream
  blow-up redshift scaling $z_b + 1 \propto \tau_b^{-2} \propto \Psi$ holds verbatim.

## Source & Attribution

- **Title**: *A new instability in clustering dark energy?*
- **Author(s)**: Farbod Hassani, Julian Adamek, Martin Kunz, Pan Shi, Peter Wittwer
- **Copyright**: Copyright © 2022 Farbod Hassani, Julian Adamek, Martin Kunz, Pan Shi, Peter Wittwer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.13098 (`arXiv:2204.13098v1`); DOI: https://doi.org/10.1088/1361-6382/ace148; arXiv astro-ph.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all analytical mathematical definitions, derivations, ODE/PDE
reductions, exact solutions, finite-time blow-up proofs, and Fourier/variance identities in
`main.tex` (`arXiv:2204.13098v1`):

- **Section 2 (`Sec:1_eq`)**: First-order weak-field $k$-essence PDE system in conformal Poisson
  gauge, effective fluid dictionary ($\delta\rho$, $\delta p$, $v^i$, $\Sigma^{ij}$, $\delta$,
  $\theta$, $\sigma$), continuity and Euler equations, symmetry and tracelessness of
  $\Sigma^{ij}$, and leading-order velocity asymptotics $v^i \sim -\nabla_i \pi$ (note that
  `main.tex:609` informally refers to $v_x \sim \nabla\pi$ up to sign convention).
- **Section 3 (`sec_3_numerics`)**: Analytical matter-domination scale-balance relation
  $|c_s^2| = |(\frac{2}{3} - w - \frac{5}{3} c_s^2)\Psi|$. The 3+1D cosmological $N$-body
  simulations (`k-evolution`), empirical grid-resolution power-law fits, and plots in Section 3
  and Appendices A.1 and A.3 are numerical experiments and are outside the scope of formal proof.
- **Section 4 (`sec:one_d`)**: Equivalence of the first-order system and the second-order
  non-linear damped wave PDE, exact $c_s^2 = 0$ power-law scale invariance and blow-up time
  scaling (including a repair and counterexample for the $\lambda^{-1}$ exponent slip on
  `main.tex:406`; see `## Formalization Notes`).
- **Section 4.1 (`Spherically`)**: 3D radial calculus on `EuclideanSpace ℝ (Fin 3)`, reduction of
  the small-$c_s^2$ PDE to $(N, r)$ coordinates, late-time Hubble function and linear potential
  ODE, matter-domination specialization and linear stability for $w < 0$, exact bidirectional
  $(\epsilon_0, \epsilon_2)$ separation near a potential extremum, early-time asymptotics as
  $N \to -\infty$, the exact global solution for $\Psi_2 < 0$ and its constant physical curvature
  limit, scale invariance of the $\epsilon_2$ ODE, and the exact spherical Hopf–Cole
  $\sinh(kr)/(kr)$ solution prescribing arbitrary local second-order Taylor data at a minimum.
- **Section 4.2 (`Planar`)**: 1+1D planar PDE and 3+1D plane-symmetric bridge, $c_s^2 = 0$
  rescaling, spatial gradient PDE and Grönwall proof that extrema remain stationary, curvature PDE
  closure to $\kappa'' = 2\kappa^2$, first integral, exact Beta/Gamma blow-up time formula
  $\tau_b(c) = \frac{2\Gamma(1/3)\Gamma(7/6)}{\sqrt{\pi}}(3/(4c))^{1/3}$ with rigorous numerical
  bracket $2.54 < \tau_b(1) < 2.56$, desingularized universal solution $U(s) = -\kappa_0 + v(s)^2$,
  existence/uniqueness/sharp blow-up at $\tau_b(c)$ for minima and $2\tau_b(c)$ (via flattening
  and sign-switch) for maxima, worked cosine potential example ($L = 2048$), linear wave limit,
  and exact 1+1D Hopf–Cole solution.
- **Appendix A.2 (`app_spatial`)**: Normalized 3D spherical top-hat window function, exact 3D
  Fourier transform $W(k, R) = 3[\sin(kR) - kR\cos(kR)]/(kR)^3$, isotropic 3D variance identity
  $\sigma_R^2 = \frac{1}{2\pi^2}\int_0^\infty P(k) W(k, R)^2 k^2\,dk$, and Gumbel extreme-value
  scaling properties linked to the Gumbel law.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with no additional axioms and no `sorry`.

## Module Map

| Module | Source correspondence | Key declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2204_13098.lean` | Paper root export | Re-exports all modules below |
| `Papers/arxiv_2204_13098/FieldEquations.lean` | Sec. 2 (`main.tex:223–271`), Sec. 3 (`358–367`), Sec. 4 (`387–407`) | `solvesFirstOrderKessence_iff_solvesSecondOrderKessence`, `solvesSecondOrderKessence_zeroCs_scaleInvariant`, `zeroCs_scaleInvariant_blowupTime`, `errata_scaleInvariance_negExponent_counterexample`, `matterDom_balance_iff` |
| `Papers/arxiv_2204_13098/SphericalSymmetry.lean` | Sec. 4.1 (`main.tex:413–489`) | `solvesSecondOrderKessenceSmallCs_radial_iff_solvesSphericalPDE`, `deriv_log_hubble_eq`, `solvesSphericalPDE_matterDom_iff`, `piTildeAnsatz_solvesSphericalPDEMatter_iff`, `epsilon2_exact_negPsi2`, `solvesEpsilon2ODE_scaleInvariant` |
| `Papers/arxiv_2204_13098/SphericalHopfCole.lean` | Sec. 4.1 (`main.tex:491–502`) | `sphericalHopfCole_reduction`, `radialSinhKernel_solves_helmholtz`, `sphericalHopfCole_exact_solution`, `sphericalHopfCole_prescribes_taylor2`, `sphericalSymmetry_joint_nonvacuity_witness` |
| `Papers/arxiv_2204_13098/CurvatureBlowupODE.lean` | Sec. 4.2 (`main.tex:556–592`) | `curvatureODE_first_integral`, `integral_inv_sqrt_one_add_cube_eq`, `integral_inv_sqrt_scaled_eq_blowupTime`, `blowupTime_one_bounds`, `universalCurvature`, `curvatureODE_min_exists_blowup`, `curvatureODE_min_unique_and_maxTime`, `curvatureODE_max_exists_blowup`, `curvatureODE_max_unique_and_maxTime` |
| `Papers/arxiv_2204_13098/PlanarPDE.lean` | Sec. 4.2 (`main.tex:508–628`) | `solvesPlanarPDE_iff_threeD_reduced`, `stationary_extremum_of_solvesPlanarGradPDE`, `curvature_at_extremum_solvesCurvatureODEOn`, `planarPDE_min_finiteTime_blowup`, `planarPDE_max_finiteTime_blowup`, `cosine_worked_example`, `planarHopfCole_solvesPlanarPDE`, `planarPDE_joint_nonvacuity_witness` |
| `Papers/arxiv_2204_13098/WindowFourier.lean` | App. A.2 (`main.tex:690–742`) | `topHatWindow3D_integral_eq_one`, `topHatWindow3D_fourierTransform_eq`, `topHatWindowFT_tendsto_zero`, `topHatVariance_eq_threeD_fourierIntegral`, `gumbelApproxMax_gumbelMeasure_Iic`, `windowFourier_joint_nonvacuity_witness` |
