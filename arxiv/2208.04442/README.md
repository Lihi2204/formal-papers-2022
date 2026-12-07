# Conserved Currents from Nonlocal Constants in Relativistic Scalar Field Theories

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All entries below refer to the compiled LaTeX source
`manuscript.tex` (`arXiv:2208.04442v1`). Each discrepancy is
accompanied by a compiling counterexample on smooth Minkowski spacetime solutions satisfying the
standing and local hypotheses of the paper (formalized in
`Papers/arxiv_2208_04442/Errata.lean`, `Papers/arxiv_2208_04442/HomogeneousDissipative.lean`,
`Papers/arxiv_2208_04442/RealApplications.lean`, and
`Papers/arxiv_2208_04442/DissipativeSpacetime.lean`) and by the corresponding amended theorem.

### 1. Auxiliary variation base point in the mixed-shift current theorem and eq. (45)

- **Location**: Subsection 3.3, Theorem 3.5 (eq. (17),
  manuscript lines 294–297) and Corollary 3.6 (eq. (20), manuscript
  lines 322–325); Subsection 4.1, eq. (45) (manuscript lines 536–543) in
  `arXiv:2208.04442v1`.
- **Note**: The condition is printed with the auxiliary variation evaluated around the
  zero field, `(\partial/\partial\varepsilon)\,\mathcal{L}(x, \varphi_\varepsilon, \partial\varphi_\varepsilon)\big|_{\varepsilon=0}`
  with `\varphi_0 = 0`, whereas the derivation in eq. (19) expands the mixed family
  `\phi_\varepsilon(x) = \phi(x + \varepsilon f(x)) + \varphi_\varepsilon(x)` around the
  background field `\phi`, producing
  `(\partial/\partial\varepsilon)\,\mathcal{L}(x, \phi + \varphi_\varepsilon, \partial(\phi + \varphi_\varepsilon))\big|_{\varepsilon=0}`.
  For quadratic and higher-order Lagrangians, evaluating at `\varphi_0 = 0` makes the left-hand
  side identically `0` regardless of `\varphi_\varepsilon`, so the printed condition holds
  trivially for arbitrary constant `f` and `\varphi_\varepsilon = \varepsilon` while the resulting
  current is not conserved; similarly in eq. (45), `(\partial/\partial\varepsilon)\,\mathcal{L}(\varepsilon\phi, \varepsilon\partial\phi)\big|_{\varepsilon=0}` vanishes identically rather than equaling `\partial_\mu\phi\,\partial^\mu\phi - m^2\phi^2 - \sum_{n\ge 3}\frac{1}{(n-1)!} g_n\phi^n`.
- **Counterexamples**:
  - `Papers.arxiv_2208_04442.counterexample_mixedShift_printed_cond` (`Errata.lean`): for 4D
    free massive Klein-Gordon (`m = 1`), `\phi(x) = \cos(x^0)`, `f(x) = e_0`, and
    `\varphi_\varepsilon(x) = \varepsilon`, the printed condition holds identically for every
    field, yet `\partial_\mu j^\mu(0) = -1 \ne 0`.
  - `Papers.arxiv_2208_04442.counterexample_x11_printed_lhs` (`Errata.lean`): on the same
    solution with `\varphi_\varepsilon = \varepsilon\phi`, the printed left-hand side of
    eq. (45) is `0` at `0`, while the right-hand side and the variation around `\phi`
    both equal `-1`.
- **Amended statements**: `Papers.arxiv_2208_04442.mixedShiftCurrent_conserved`,
  `Papers.arxiv_2208_04442.energyMomentumGeneratedCurrent_conserved` (`ConservedCurrents.lean`),
  and `Papers.arxiv_2208_04442.lagrangianVariationDeriv_realNonlinear_dilatation_aux`
  (`RealApplications.lean`), using `lagrangianVariationDeriv L (fun ε y ↦ φ y + Ψ ε y) x`.

### 2. Sign of `2 x_\mu J^\mu` in the spacetime modulus identity and `D = 1` scaling dimension note

- **Location**: Subsection 3.4, eq. (29) and preceding prose (manuscript lines
  395–401), and Subsection 4.1, eq. (49) (manuscript lines 560–563) in
  `arXiv:2208.04442v1`.
- **Note**:
  1. Contracting `H^{\mu\nu} = \frac{1}{2}\Delta_D\eta^{\mu\nu}\phi^2 + \frac{1}{2}x^\alpha x_\alpha T^{\mu\nu} - x^\nu J^\mu`
     with `\eta_{\mu\nu}` gives
     `2 H^\mu_\mu = D\Delta_D\phi^2 + x^\alpha x_\alpha T^\mu_\mu - 2 x_\mu J^\mu`,
     so solving for `D\Delta_D\phi^2` yields
     `2 H^\mu_\mu - x^\alpha x_\alpha T^\mu_\mu + 2 x_\mu J^\mu` with `+ 2 x_\mu J^\mu` rather
     than the printed `- 2 x_\mu J^\mu` in eq. (29) and eq. (49).
  2. In line 395, for `D = 1`, `\Delta_1 = (1 - 2)/2 = -1/2` and `\Delta_1^{-1} = -2`, so the
     homogeneity degree is `k = 1 \cdot \Delta_1^{-1} = -2` (printed in prose as `\Delta_1 = -2`
     and `k = 1 \cdot \Delta_1 = -2`).
- **Counterexamples**:
  - `Papers.arxiv_2208_04442.exists_dist_printed_sign_counterexample`
    (`HomogeneousDissipative.lean`): 4D free massless solution `\phi(x) = x^0` at the null vector
    `x = e_0 + e_1` gives `|\phi(e_0 + e_1)| = 1` while the printed radicand equals `-1 < 0`
    (so no real square root exists, and Lean's `Real.sqrt` evaluates to `0`).
  - `Papers.arxiv_2208_04442.counterexample_distMass_phi4_printed_sign` (`Errata.lean`): 4D
    interacting massless `\phi^4` solution `\phi(x) = (x^0)^{-1}` with `g_4 = -12` on
    `\{x \mid x^0 > 0\}` at `x = e_0` gives `|\phi(e_0)| = 1` while the printed formula evaluates
    to `\sqrt{2}`.
  - `Papers.arxiv_2208_04442.scalingDim_one_ne_neg_two` (`Errata.lean`): `\Delta_1 \ne -2`.
- **Amended statements**: `Papers.arxiv_2208_04442.sq_field_eq_homCurrents_trace`,
  `Papers.arxiv_2208_04442.abs_field_eq_sqrt_homCurrents`,
  `Papers.arxiv_2208_04442.abs_field_eq_sqrt_homCurrents_one` (`HomogeneousDissipative.lean`),
  and `Papers.arxiv_2208_04442.abs_field_realPhi4_eq_sqrt` (`RealApplications.lean`).

### 3. Missing dimension factor `1 / D` in the finite-invariance current

- **Location**: Subsection 3.6, Theorem 3.9, eq. (35) and proof
  (manuscript lines 450–462) in `arXiv:2208.04442v1`.
- **Note**: In `D` spacetime dimensions, `\partial_\mu (\xi x^\mu) = D\xi`, not `\xi`.
  Therefore `\psi^\mu = \xi x^\mu` satisfies `\partial_\mu \psi^\mu = \xi` only when `D = 1` or
  `\xi = 0`. For general `D \ne 0`, the total-divergence vector is `\psi^\mu = (\xi / D) x^\mu`
  and the conserved current is
  `j^\mu = (\delta\mathcal{L}/\delta(\partial_\mu\phi))(\partial\phi_\varepsilon/\partial\varepsilon|_{\varepsilon=0}) - (\xi / D) x^\mu`.
- **Counterexample**: `Papers.arxiv_2208_04442.counterexample_finiteInvariance_printed_current`
  (`Errata.lean`): in `D = 4`, for `\mathcal{L} = \frac{1}{2}\partial_\mu\phi\,\partial^\mu\phi + \phi`,
  solution `\phi(x) = \frac{1}{2}(x^0)^2`, and shift `\phi_\varepsilon = \phi + \varepsilon`
  (`\xi = 1`), the printed current with `-\xi x^\mu` has divergence `-3 \ne 0` at `0`, while the
  repaired current with `-(\xi / 4) x^\mu` is conserved everywhere.
- **Amended statements**: `Papers.arxiv_2208_04442.finiteInvarianceCurrent_conserved`,
  `Papers.arxiv_2208_04442.strictInvarianceCurrent_conserved`, and
  `Papers.arxiv_2208_04442.finiteInvarianceCurrent_conserved_one` (`ConservedCurrents.lean`).

### 4. Proportionality constant `\rho` for the real free Klein-Gordon theory

- **Location**: Subsection 4.1 (manuscript line 522; also line 505 typo
  `\partial\phi_\varepsilon/\partial\varepsilon|_{\varepsilon=0} = \partial_\mu\phi` for
  `\phi_\varepsilon = (1+\varepsilon)\phi`, whereas the derivative is `\phi` as used in
  eq. (41)) in `arXiv:2208.04442v1`.
- **Note**: For `\mathcal{L}_{(m,0)} = \frac{1}{2}\partial_\mu\phi\,\partial^\mu\phi - \frac{1}{2}m^2\phi^2`,
  one has `\delta\mathcal{L}/\delta\phi = -m^2\phi` and
  `\delta\mathcal{L}/\delta(\partial^\mu\phi) = \partial_\mu\phi`, so
  `\delta\mathcal{L}/\delta(\partial^\mu\phi) = \rho\,\partial_\mu(\delta\mathcal{L}/\delta\phi)`
  holds for `m \ne 0` with `\rho = -m^{-2}` (matching Subsection 4.2, line 608), not
  the printed `\rho = 1/(2m^2)`. With the printed value `\rho = 1/(2m^2)`, `K^\mu_\nu` neither
  equals `T^\mu_\nu` nor is conserved.
- **Counterexamples**:
  - `Papers.arxiv_2208_04442.counterexample_freeKG_printed_rho` (`Errata.lean`): for `m = 1`
    and `\phi(x) = \cos(x^0)`, the condition fails, `K^0_0(0) = -1/4 \ne 1/2 = T^0_0(0)`, and
    `\partial_\mu K^\mu_0((\pi/4)e_0) = 3/4 \ne 0`.
  - `Papers.arxiv_2208_04442.not_satisfiesProportionalDerivCondOn_freeKG_printed_rho`
    (`RealApplications.lean`).
- **Amended statements**: `Papers.arxiv_2208_04442.satisfiesProportionalDerivCondOn_freeKG`,
  `Papers.arxiv_2208_04442.proportionalDerivTensor_freeKG_eq_energyMomentum`, and
  `Papers.arxiv_2208_04442.proportionalDerivCurrent_freeKG_conserved` (`RealApplications.lean`).

### 5. Complex nonlinear interacting scalar field theory equations

- **Location**: Subsection 4.2, eq. (52) (manuscript lines 584–592),
  eq. (53) (manuscript lines 604–606), eq. (54) (manuscript lines 615–617),
  eq. (55) (manuscript lines 619–621), and eq. (56) (manuscript
  lines 627–629) in `arXiv:2208.04442v1`.
- **Note**: For `\mathcal{L}_{(m,v)} = \partial_\mu\phi\,\partial^\mu\phi^* - m^2|\phi|^2 - \sum_{n=2}^\infty \frac{1}{n!} v_{2n}|\phi|^{2n}`:
  1. Eq. (52): differentiating `\frac{1}{n!} v_{2n} (\phi\phi^*)^n` with respect to
     `\phi^*` yields `\frac{1}{(n-1)!} v_{2n} |\phi|^{2n-2}\phi` (not `\frac{2}{(n-1)!} v_{2n} |\phi|^{2n-1}\phi`).
  2. Eq. (53): `-\delta^\mu_\nu \mathcal{L}_{(m,v)}` contains `-\sum_{n=2}^\infty \frac{1}{n!} v_{2n}|\phi|^{2n}` inside the bracket (not `+\sum_{n=2}^\infty`).
  3. Eq. (54): `x^\alpha T^\mu_\alpha` carries `-\delta^\mu_\alpha \mathcal{L}_{(0,v_4)}` (not `+\delta^\alpha_\mu \mathcal{L}_{(0,v_4)}`).
  4. Eqs. (55) and (56): because the complex kinetic normalization
     `\partial_\mu\phi\,\partial^\mu\phi^*` is twice the canonical real normalization
     `\frac{1}{2}\partial_\mu\phi_1\,\partial^\mu\phi_1 + \frac{1}{2}\partial_\mu\phi_2\,\partial^\mu\phi_2`,
     `J^\mu_{(0,v_4)} = \partial^\mu(|\phi|^2) + x^\alpha T^\mu_{\alpha,(0,v_4)}` requires
     `H^{\mu\nu}_{(0,v_4)} = \eta^{\mu\nu}|\phi|^2 + \frac{1}{2}x^\alpha x_\alpha T^{\mu\nu}_{(0,v_4)} - x^\nu J^\mu_{(0,v_4)}`
     (coefficient `1` rather than `\frac{1}{2}` on `\eta^{\mu\nu}|\phi|^2`). Contracting with
     `\eta_{\mu\nu}` then gives `8|\phi|^2 = 2 H^\mu_\mu - x^\alpha x_\alpha T^\mu_\mu + 2 x_\mu J^\mu`,
     so `|\phi| = \frac{1}{2\sqrt{2}}\sqrt{2 H^\mu_\mu - x^\alpha x_\alpha T^\mu_\mu + 2 x_\mu J^\mu}`
     (prefactor `1/(2\sqrt{2})` and sign `+ 2 x_\mu J^\mu`).
- **Counterexamples**:
  - `Papers.arxiv_2208_04442.counterexample_complexEOM_printed` (`Errata.lean`): on smooth
    exact solutions `\phi_1(x) = e^{ix^0}` (`v_4 = 1`) and `\phi_2(x) = 2e^{ix^0}` (`v_4 = 1/4`),
    the printed equation evaluates to `1 \ne 0` and `6 \ne 0` at `0`.
  - `Papers.arxiv_2208_04442.counterexample_complexEM_printed_sign` (`Errata.lean`): on
    `\phi(x) = (x^0)^{-1}` (`v_4 = -2`) on `\{x \mid x^0 > 0\}`, the printed `T^\mu_0` has
    divergence `-8 \ne 0` at `e_0`.
  - `Papers.arxiv_2208_04442.counterexample_complexPhi4J_printed_sign` (`Errata.lean`): on
    `\phi(x) = e^{ix^0}` (`v_4 = 1`), the printed `J^\mu` has divergence `4 \ne 0` at `0`.
  - `Papers.arxiv_2208_04442.counterexample_complexPhi4H_printed_coeff` (`Errata.lean`): on
    `\phi(x) = (x^0)^{-1}` (`v_4 = -2`), the printed `H^{\mu 0}` (even with repaired `T, J`) has
    divergence `1 \ne 0` at `e_0`.
  - `Papers.arxiv_2208_04442.counterexample_complexPhi4Dist_printed` (`Errata.lean`): on
    `\phi(x) = e^{ix^0}` (`v_4 = 1`), the printed modulus formula evaluates to `\sqrt{2} \ne 1`
    at `0` with repaired `H`, and yields radicand `-2` (giving `0 \ne 1`) at `e_0` with the
    printed `H`.
- **Amended statements**: `Papers.arxiv_2208_04442.IsComplexNonlinearSolOn`,
  `Papers.arxiv_2208_04442.complexEnergyMomentumCurrent_conserved`,
  `Papers.arxiv_2208_04442.complexPhi4CurrentJ_conserved`,
  `Papers.arxiv_2208_04442.complexPhi4CurrentH_conserved`, and
  `Papers.arxiv_2208_04442.norm_complexPhi4_eq_sqrt` (`ComplexApplications.lean`).

### 6. Index contraction in the dissipative Klein-Gordon conserved current

- **Location**: Subsection 4.3, eq. (60) (manuscript lines 655–657) in
  `arXiv:2208.04442v1`.
- **Note**: Theorem 3.8 (eq. (31)) contracts `h_\nu^{-1}` with the
  contravariant energy-momentum tensor `T_L^{\mu\nu} = \partial^\mu\phi\,\partial^\nu\phi - \eta^{\mu\nu} L`,
  whereas eq. (60) substitutes the mixed-index tensor
  `T^\mu_{L,\nu} = \partial^\mu\phi\,\partial_\nu\phi - \delta^\mu_\nu L`. Whenever `h` has a
  nonzero spacelike component (so `\eta^{\nu\nu} = -1 \ne +1`), the mixed-index contraction is
  not conserved.
- **Counterexamples**:
  - `Papers.arxiv_2208_04442.counterexample_dissipativeKG_printed_current` (`Errata.lean`): for
    `h = e_1`, `h^{-1} = -e_1`, `m = 1`, and `\phi(x) = \cos(x^0)`, the printed mixed-index
    current has divergence `-2 \ne 0` at `0`.
  - `Papers.arxiv_2208_04442.exists_dissipativeKG_printed_mixed_counterexample`
    (`DissipativeSpacetime.lean`).
- **Amended statements**: `Papers.arxiv_2208_04442.dissipativeKGCurrent`,
  `Papers.arxiv_2208_04442.dissipativeKGCurrent_conserved`, and
  `Papers.arxiv_2208_04442.dissipativeKGCurrent_conserved_of_nonnull`
  (`DissipativeSpacetime.lean`).

## Source & Attribution

- **Title**: *Conserved currents from nonlocal constants in relativistic scalar field theories*
- **Author(s)**: Mattia Scomparin
- **Copyright**: Copyright © 2022 Mattia Scomparin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.04442 (`arXiv:2208.04442v1`); arXiv math-ph (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, theorems, corollaries, and applications of
`arXiv:2208.04442v1` on flat `D`-dimensional Minkowski spacetime `EuclideanSpace ℝ (Fin D)` with
metric `\eta_{\mu\nu} = \mathrm{diag}(+1, -1, \dots, -1)`, proved entirely under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems and zero
open-conjecture assumptions.

Surface and volume integrals in Section 2 use compact smooth-boundary domains
(`TauCeti.PDE.IsCompactSmoothDomain`) and the outward Gauss-Green divergence theorem
(`TauCeti.PDE.gaussGreen_outward`) together with a one-dimensional interval specialization
recovering the Gorni-Zampieri nonlocal constant of motion via the fundamental theorem of calculus.
Six compiled-source statement discrepancies in `arXiv:2208.04442v1` are repaired with explicit
compiling counterexamples on smooth Minkowski solutions; see `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section (`arXiv:2208.04442v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1, Section 3.4 scaling/homogeneity setup | [`Basic.lean`](Papers/arxiv_2208_04442/Basic.lean) | `minkowskiMetric`, `minkowskiInner`, `partialCoord`, `spacetimeGrad`, `dalembertian`, `Lagrangian`, `eulerLagrangeOp`, `IsEulerLagrangeSolOn`, `IsConservedCurrentOn`, `scalingDim`, `IsPosHomogeneous`, `mul_deriv_eq_of_isPosHomogeneous` |
| Section 2: Def. 2.1, Thm. 2.2; Section 3: Def. 3.1, Thm. 3.2 | [`NonlocalConstants.lean`](Papers/arxiv_2208_04442/NonlocalConstants.lean) | `IsPerturbedFieldAt`, `IsPerturbedFieldOn`, `nonlocalConstant`, `nonlocalConstant_eq_zero`, `nonlocalConstant1D_const`, `SatisfiesTotalDivAt`, `noetherNonlocalCurrent`, `isConservedCurrentOn_of_totalDiv` |
| Sections 3.1–3.3, 3.6: Thm. 3.3, Thm. 3.4, Thm. 3.5, Cor. 3.6, Thm. 3.9 | [`ConservedCurrents.lean`](Papers/arxiv_2208_04442/ConservedCurrents.lean) | `energyMomentumTensor`, `energyMomentumCurrent_conserved`, `proportionalDerivTensor`, `proportionalDerivCurrent_conserved`, `mixedShiftCurrent_conserved`, `energyMomentumGeneratedCurrent_conserved`, `finiteInvarianceCurrent_conserved`, `strictInvarianceCurrent_conserved` |
| Sections 3.4–3.5: Thm. 3.7, eq. (29), Thm. 3.8 | [`HomogeneousDissipative.lean`](Papers/arxiv_2208_04442/HomogeneousDissipative.lean) | `canonicalLagrangian`, `homCurrentJ_conserved`, `homCurrentH_conserved`, `exists_homCurrentH_not_symm`, `abs_field_eq_sqrt_homCurrents`, `dissipativeLagrangian`, `dissipativeCurrent_conserved`, `dissipativeCurrent_conserved_of_nonnull` |
| Section 4.1: Nonlinear interacting real scalar field theory | [`RealApplications.lean`](Papers/arxiv_2208_04442/RealApplications.lean) | `realNonlinearPotential`, `realNonlinearLagrangian`, `nonlocalConstant_realNonlinear_shift_neg_one_eq_zero`, `nonlocalConstant_realNonlinear_scale_eq_zero`, `energyMomentumCurrent_realNonlinearLagrangian_conserved`, `proportionalDerivCurrent_freeKG_conserved`, `realPhi4Current_conserved`, `homCurrentJ_realPhi4_conserved`, `homCurrentH_realPhi4_conserved`, `abs_field_realPhi4_eq_sqrt`, `freeKGPlaneWave_nonvacuity`, `masslessPhi4Sol_nonvacuity` |
| Section 4.2: Nonlinear interacting complex scalar field theory | [`ComplexApplications.lean`](Papers/arxiv_2208_04442/ComplexApplications.lean) | `complexNonlinearLagrangian`, `IsComplexNonlinearSolOn`, `complexEnergyMomentumCurrent_conserved`, `complexProportionalDerivTensor_eq_energyMomentum`, `complexPhi4CurrentJ_conserved`, `complexPhi4CurrentH_conserved`, `norm_complexPhi4_eq_sqrt`, `complexU1Current_conserved`, `complexPhi4_planeWave_witness` |
| Sections 4.3–4.4: Dissipative Klein-Gordon and spacetime-dependent degeneracy removal | [`DissipativeSpacetime.lean`](Papers/arxiv_2208_04442/DissipativeSpacetime.lean) | `dissipativeKGLagrangian`, `dissipativeKGCurrent_conserved`, `dissipativeKG_witness`, `spacetimeDepLagrangian`, `satisfiesProportionalDerivCondOn_spacetimeDep`, `two_mul_proportionalDerivTensor_spacetimeDep`, `proportionalDerivCurrent_spacetimeDep_conserved`, `spacetimeDep_degeneracy_removal_witness` |
| Compiled-source discrepancy counterexamples | [`Errata.lean`](Papers/arxiv_2208_04442/Errata.lean) | `counterexample_mixedShift_printed_cond`, `counterexample_x11_printed_lhs`, `counterexample_distMass_phi4_printed_sign`, `scalingDim_one_ne_neg_two`, `counterexample_finiteInvariance_printed_current`, `counterexample_freeKG_printed_rho`, `counterexample_complexEOM_printed`, `counterexample_complexEM_printed_sign`, `counterexample_complexPhi4J_printed_sign`, `counterexample_complexPhi4H_printed_coeff`, `counterexample_complexPhi4Dist_printed`, `counterexample_dissipativeKG_printed_current` |

All modules are re-exported by [`Papers/arxiv_2208_04442.lean`](Papers/arxiv_2208_04442/) inside
`namespace Papers.arxiv_2208_04442`.

## Building

```bash
lake build
```
