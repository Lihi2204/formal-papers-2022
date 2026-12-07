# Formalization of `arXiv:2207.09678v1`: *Optimal Structures for Failure Resistance Under Impact*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The items below record statement discrepancies identified while formalizing Andrew Akerson, *Optimal Structures for Failure Resistance Under Impact* (`main.tex`, `arXiv:2207.09678v1`). Each entry cites the exact compiled location, states the mathematical obstruction, points to a compiling Lean 4 counterexample on canonical carriers under all standing assumptions, and gives the amended statement proved in the formalization.

---

### 1. Section 4.1: Strict inequality $B_e(\eta_{\min}) < \delta_p$ fails for $\delta_p = k_1 \eta_{\min}$

- **Source location**: `main.tex`, Section 4.1, lines 503 and 533–535 (Figure 4 caption at line 541).
- **Preprint statement**: Requires $B_e(\eta_{\min}) < \delta_p$ (line 503) and $B_e(\eta_{\min}) \ll \delta_p < \delta_a \ll 1$ (line 533) for the shifted plastic and damage Bézier curves $B_p(\eta) = (B_e(\eta) + \delta_p)/(1 + \delta_p)$ and $B_a(\eta) = (B_e(\eta) + \delta_a)/(1 + \delta_a)$, while selecting $\delta_p = k_1 \eta_{\min}$ and $\delta_a = 9 k_1 \eta_{\min}$ (line 535, with $k_1 = 0.2, k_2 = 5.0, \eta_{\min} = 0.01$ in Figure 4 and $(k_1, k_2) \in \{(0.5, 2.0), (0.125, 8.0)\}$ in Section 5.1).
- **Note**: For any admissible slope pair $0 < k_1 < 1 < k_2$, the cubic Bézier curve $B_e$ is strictly convex on $[0, 1]$ with $B_e(0) = 0$ and $B_e'(0) = k_1$, so $k_1 \eta < B_e(\eta)$ for every $\eta \in (0, 1]$. Consequently $\delta_p = k_1 \eta_{\min} < B_e(\eta_{\min})$, the reverse of $B_e(\eta_{\min}) < \delta_p$.
- **Counterexamples & repair (`MaterialInterpolation.lean`)**:
  - General theorem `deltaP_lt_bezierElastic_of_eq_k1_mul` / `not_bezierElastic_lt_deltaP_of_eq_k1_mul`, instantiated on all three preprint parameter sets in `not_bezierElastic_lt_deltaP_fig4` ($1/500 < B_e(0.01) < 203/100000$ in `fig4_bezierElastic_etaMin_bounds`), `not_bezierElastic_lt_deltaP_early`, and `not_bezierElastic_lt_deltaP_late`.
  - **Formalization**: The three design criteria actually used in Section 4.1—strong voids ($1 < B_p(\eta_{\min}) / B_e(\eta_{\min})$), boundary-condition preservation ($B_a(\eta_{\min}) < B_a(1)$), and tough voids ($B_p(\eta_{\min}) / B_e(\eta_{\min}) < B_a(\eta_{\min}) / B_e(\eta_{\min})$)—along with monotonicity propagation on $[\eta_1, \eta_2]$ hold unconditionally whenever $0 < \delta_p < \delta_a$ without assuming $B_e(\eta_{\min}) < \delta_p$ (`sec4_strongVoids_repaired`, `sec4_bcPreservation_repaired`, `sec4_toughVoids_repaired`, `sec4_intermediate_repaired`, `fig4_plasticRatio_etaMin_gt`, `fig4_damageRatio_etaMin_bounds`, and `fig4_intermediate_bounds`).

---

### 2. Section 2.2 Eq. (14b), Section 3.2.2 Eq. (47), and Appendix A Eq. (74): $\partial\bar{\psi}^*/\partial\dot{q}$ printed instead of $\partial\bar{g}^*/\partial\dot{q}$

- **Source location**: `main.tex`, Section 2.2 Eq. (14b) (line 189), Section 3.2.2 Eq. (47) (lines 442–443), and Appendix A Eq. (74) (line 837).
- **Preprint statement**: Writes the plastic dual-momentum bracket as $\gamma(\bar{\sigma}_M - \sigma_0 - \partial\bar{\psi}^*/\partial\dot{q})$ (where $\bar{\psi}^*(\dot{a}) = 0$ is the damage dissipation potential, so $\partial\bar{\psi}^*/\partial\dot{q} = 0$), even though the variation in Appendix A Eq. (69) (line 803) produces $-\partial\bar{g}^*/\partial\dot{q}$.
- **Note**: On any active viscoplastic step ($\dot{q} > 0$), the forward yield relation (Eq. (10b)) gives $\bar{\sigma}_M - \sigma_0 = \partial\bar{g}^*/\partial\dot{q} > 0$. Replacing $\partial\bar{g}^*/\partial\dot{q}$ with $\partial\bar{\psi}^*/\partial\dot{q} = 0$ leaves a residual $\gamma \, \partial\bar{g}^*/\partial\dot{q} \neq 0$, violating state-variation cancellation over $[0, T]$.
- **Counterexamples & repair (`AdjointErrataAndMinimization.lean`, `AdjointNumerics.lean`)**:
  - `repaired_vs_literal_yield_bracket` proves the exact shift $-\gamma \, \partial\bar{g}^*/\partial\dot{q}$ between `adjointPlasticMomentum` and `adjointPlasticMomentumLiteral`.
  - `table1_literal_adjoint_counterexample_and_repair` exhibits an active Perzyna shear trajectory on `table1Material` over $[0, 1]$ satisfying forward yield, associative flow, $\delta q(0) = 0$, and $\gamma(1) = 0$: solving the literal Eq. (14b)/(74) ODE leaves the $(\delta q, \delta\dot{q})$ state-variation integral equal to $-1/400 \neq 0$, whereas solving the repaired ODE makes the variation integral vanish identically.
  - Discrete Eq. (47) counterpart: `adjointPlasticGammaBracketLiteral` and `adjointPlasticGammaBracketLiteral_ne_repaired` in `AdjointNumerics.lean`, while `IsAdjointPlasticStep` and `existsUnique_isAdjointPlasticStep` use the repaired bracket.

---

### 3. Section 3.1.2 Eq. (23): Singular mass matrix index and inverted boundary traction sign

- **Source location**: `main.tex`, Section 3.1.2 Eq. (23) (line 253).
- **Preprint statement**: Prints $M_{ij} = \int_\Omega \rho(x) N_i^u \cdot N_i^u\,\mathrm{d}\Omega$ and $F_j^n = \int_\Omega [-\partial W^e / \partial\varepsilon \cdot \nabla N_j^u + f_b \cdot N_j^u]\,\mathrm{d}\Omega - \int_{\partial_f\Omega} f \cdot N_j^u\,\mathrm{d}\Omega$.
- **Note**:
  1. Repeating index $i$ in $N_i^u \cdot N_i^u$ makes every column of $M$ identical, so $\det(M) = 0$ for all $n_u \ge 2$ and $M^{-1}$ in Eq. (22) fails to exist. The consistent Galerkin mass matrix uses $N_i^u \cdot N_j^u$.
  2. Subtracting the traction term $-\int_{\partial_f\Omega} f \cdot N_j^u\,\mathrm{d}S$ reverses the sign relative to the continuous momentum balance Eq. (10a) (`weakMomentumResidual`), giving $-\int_{\partial_f\Omega} f \cdot \delta u$ instead of $+\int_{\partial_f\Omega} f \cdot \delta u$ on the right-hand side of $M \ddot{u} = F$.
- **Counterexample & repair (`ForwardNumerics.lean`)**:
  - `det_dispMassMatrixLiteral_eq_zero` and `not_isUnit_dispMassMatrixLiteral` prove singularity of `dispMassMatrixLiteral` for any $n_u \ge 2$.
  - `posDef_dispMassMatrix` proves symmetry and positive definiteness of `dispMassMatrix`, and `dispMassMatrix_mulVec_eq_dispForce_iff` proves equivalence between `dispMassMatrix Ω rho Nu *ᵥ udd = dispForce ...` and the Galerkin momentum equation.
  - `unitBall3D_dispMassAndTraction_counterexample` constructs explicit $H^1(B(0, 1); \mathbb{R}^3)$ shape functions (`Nu : Fin 2 → H1V(unitBall3D)`) and positive traction `tr = ![1, 1]` where `dispMassMatrixLiteral` is non-invertible while `dispMassMatrix` is positive definite, `explicitAccel M F ⬝ᵥ tr > 0`, and `explicitAccel M FLit ⬝ᵥ tr < 0`.

---

### 4. Section 3.2.2 Eq. (39): Missing $\Delta t$ factor in Step 1 adjoint damage ADMM denominator

- **Source location**: `main.tex`, Section 3.2.2 Eq. (39) (line 399).
- **Preprint statement**: Prints the Step 1 denominator as $\dot{\alpha}_g^n \bar{\psi}^{*\prime\prime}|_{t_n} + \tilde{D}_{a,g}^n + \dot{\alpha}_g^n \left( \left[\partial^2 W^e/\partial\alpha^2 + \frac{G_c}{4\ell c_w} \partial^2 w^a/\partial a^2\right]_{t_n} + d''\left[W^p + \int_0^t g^*\,\mathrm{d}\tau\right]_{t_n} + r \right)$, omitting $\Delta t$ from the $\dot{\alpha}_g^n(\dots + r)$ bracket.
- **Note**: In the implicit forward-Euler discretization of Eq. (34b) / Appendix B Eq. (83) (lines 362–363, 911–912), the right-hand side terms (including the local quadratic stiffness and penalty $r \dot{\alpha}_g^n b_g^n$) are multiplied by $\Delta t$ when solving for $\tilde{b}_g^{i+1}$. Omitting $\Delta t$ is dimensionally inconsistent and produces an update that does not solve the discrete Euler step.
- **Counterexample & repair (`AdjointNumerics.lean`)**:
  - `adjointAdmmStep1Denom` and `adjointAdmmStep1` restore the $\Delta t$ factor and satisfy `adjointAdmmStep1_eq_iff_euler` (and positivity `adjointAdmmStep1Denom_pos_of_active` / `adjointAdmmStep1Denom_pos_of_inactive`).
  - `eq39_missing_dt_counterexample_and_repair` instantiates `table1Material` with $\Delta t = 1/10, \dot{\alpha} = 1, \tilde{D}_a = 0, r = 1, z = 1$, showing `bRep = 8000/8003` satisfies the discrete Euler equation whereas literal `bLit = 800/8003` violates it.

---

### 5. Appendix B Eq. (77): Reversed time-difference sign on the inactive set $\Omega_{\dot{a}_n = 0}$

- **Source location**: `main.tex`, Appendix B Eq. (77) (line 866).
- **Preprint statement**: On $\Omega_{\dot{a}_n = 0}$, writes $\frac{1}{\Delta t}[b^n D_a|_{t_n} - (b^{n+1} D_a|_{t_{n+1}} + \bar{\psi}^{*\prime\prime}|_{t_{n+1}} b^{n+1} \dot{a}^{n+1})] = \partial o/\partial a|_{t_n} + \partial^2 W^e/(\partial a \partial\varepsilon)|_{t_n} \cdot \nabla\xi^n$.
- **Note**: Because the forward-Euler discretization differentiates forward from $t_n$ to $t_{n+1}$ (as written on $\Omega_{\dot{a}_n > 0}$ at line 864 and in Eqs. (82)–(83) at lines 903, 911), the numerator should be $P^{n+1} - b^n D_a|_{t_n}$ rather than $b^n D_a|_{t_n} - P^{n+1}$.
- **Counterexample & repair (`AdjointErrataAndMinimization.lean`)**:
  - `appBInactiveEulerLiteral`, `appBInactiveEulerRepaired`, and `appB_errata_counterexamples_and_repairs` (at $\Delta t = 1, P^{n+1} = 1, \mathrm{src} = 1$, the literal equation requires $b^n D_a|_{t_n} = 2$ while the consistent Euler relation Eq. (82)–(83) gives $b^n D_a|_{t_n} = 0$, contradicting $2 \neq 0$).

---

### 6. Appendix B Eqs. (77), (79), (80), (82), and (83): Omitted $\frac{G_c}{4 c_w \ell}\frac{\partial^2 w^a}{\partial a^2}$ stiffness and unsplit $z$-vs-$\zeta$ evaluation in Eq. (80)

- **Source location**: `main.tex`, Appendix B Eqs. (77), (79), (80), (82), and (83) (lines 864, 879, 885–886, 900–901, 912).
- **Preprint statement**:
  1. Eqs. (77), (79), (80), (82), and (83) omit the damage-hardening second derivative $\frac{G_c}{4 c_w \ell}\frac{\partial^2 w^a}{\partial a^2}$ from the quadratic stiffness multiplying $z$ / $\zeta^n$ / $\dot{a}^n b^n$, even though it is present in Eqs. (14d), (34b), (39), (69), (74), and (75).
  2. Eq. (80) (lines 885–886) writes the local time-difference, source, and quadratic stiffness terms inside $\hat{\mathcal{L}}(z, \zeta, \chi)$ as functions of $z$ instead of the split field $\zeta$.
- **Note**:
  1. Omitting $\frac{G_c}{4 c_w \ell}\frac{\partial^2 w^a}{\partial a^2}$ shifts the quadratic damage stiffness coefficient (by $3/8000 \neq 0$ on `table1Material` when $w_1 = 0.95 < 1$).
  2. Evaluating the local reaction terms in $z$ leaves $\partial_\zeta \hat{\mathcal{L}}_{\mathrm{lit}} = -(r(z-\zeta)+\chi)$, losing all time-difference, source, and stiffness terms in the $\zeta$-stationarity condition rather than recovering the repaired Eq. (82).
- **Counterexamples & repair (`AdjointErrataAndMinimization.lean`)**:
  - `adjointDamageQuadStiff` vs. `adjointDamageQuadStiffLiteral`, `appBSaddleIntegrandRepaired` vs. `appBSaddleIntegrandLiteral`, `hasDerivAt_appBSaddleIntegrandRepaired_zeta` vs. `hasDerivAt_appBSaddleIntegrandLiteral_zeta`, `appBSaddleIntegrandRepaired_zeta_stationary_iff` (proving equivalence with repaired Eq. (82)), `appBSaddleGlobalEnergy` / `hasFDerivAt_appBSaddleGlobalEnergy_z` (proving equivalence of the $z$-variation with Eq. (81a)), and `appB_errata_counterexamples_and_repairs` (verifying both the $3/8000 \neq 0$ stiffness shift on `table1Material` and $\partial_\zeta \hat{\mathcal{L}}_{\mathrm{lit}} = -1 \neq 0$ at a stationary solution $(z, \zeta, \chi) = (1, 1, 1)$ of repaired Eq. (82)).

## Source & Attribution

- **Title**: *Optimal Structures for Failure Resistance Under Impact*
- **Author(s)**: Andrew Akerson
- **Copyright**: Copyright © 2022 Andrew Akerson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.09678 (`arXiv:2207.09678v1`); DOI: https://doi.org/10.1016/j.jmps.2022.105172
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint `main.tex` (`arXiv:2207.09678v1`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization is verified **under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)** with zero `sorry`s and zero additional axioms or external theorem postulates. All declarations live strictly inside `namespace Papers.arxiv_2207_09678` and are re-exported via [`Papers/arxiv-2207.09678.lean`](Papers/arxiv_2207_09678/).

The mathematical content of `main.tex` (`arXiv:2207.09678v1`)—covering the variational elastoplastic gradient-damage model, tension–compression split, power-law hardening and Perzyna viscoplasticity, continuous forward and adjoint evolution and sensitivity cancellation, finite-element and ADMM forward/adjoint discretizations, backward-Euler $J_2$ return mapping and Sherman–Morrison/Schur-complement adjoint plastic inversion, solid–void Bézier and two-material power-law interpolations, cone-weight density filtering, impact objectives, loading profiles, asymmetric contact layers, Appendix A–B derivations, and Tables 1–2 / Figures 4, 5, and 7–11 parameter checks—is formalized faithfully on canonical Sobolev, $L^p$, Bochner, subdifferential, continuum-strain, and linear-algebra carriers. Empirical `deal.II` finite-element mesh-convergence plots, CPU wall-time measurements, and post-processed design figures in Sections 3.1.3 and 5 are computational experiments rather than mathematical theorems; the analytical norms, loading profiles, continuation paths, and material/objective functionals underlying those examples are formalized.

Several mathematical discrepancies discovered in `arXiv:2207.09678v1` (in Section 4.1's $B_e(\eta_{\min}) < \delta_p$ criterion, the Eq. (14b)/(47)/(74) plastic dual-momentum yield bracket, the Eq. (23) mass matrix and boundary traction sign, the Eq. (39) missing $\Delta t$ factor, and Appendix B Eqs. (77)–(83)) are documented with compiling counterexamples and proved repairs in `## Formalization Notes`.

## Canonical Shared Carriers Reused

- Sobolev spaces and vector elasticity kinematics: `TauCeti.W1p`, `TauCeti.W1p0`, `TauCeti.PDE.SobolevH1Vec`, `Matrix.deformationMatrix`, `Matrix.infinitesimalStrain`, `Elasticity.deviatoric`, `Elasticity.vonMisesStrain`, `Elasticity.IsKuhnTuckerPlastic`, `Elasticity.frobenius_inner_eq_infinitesimalStrain`
- Function spaces, subdifferentials, and integration by parts: `MeasureTheory.Lp`, `MeasureTheory.lpNorm`, `TauCeti.subdifferential`, `TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport`
- Calculus, convexity, and matrix positivity: `EuclideanSpace ℝ (Fin d)`, `HasFDerivAt`, `HasGradientAt`, `StrongConvexOn`, `StrictConvexOn`, `StrictConcaveOn`, `Matrix.PosDef`, `intervalIntegral`

## Module Map

| Module | Lines | Source Coverage (`main.tex`, `arXiv:2207.09678v1`) | Key Declarations |
|:--- | ---: |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2207_09678/Defs.lean) | 774 | Secs. 2.1, 3.1.2, 4.1–4.2, 5.1–5.2; Tables 1–2; Fig. 4 | `ElastoplasticMaterial`, `SolidVoidInterpolation`, `TwoMaterialComposite`, `ImpactObjectiveWeights`, `AdmmPenaltyRule`, `TimeGrid`, `uniformTimeGrid`, `table1Material`, `table2ToughMaterial`, `table2StrongMaterial`, `fig4Interpolation` |
| [`MaterialInterpolation.lean`](Papers/arxiv_2207_09678/MaterialInterpolation.lean) | 1233 | Sec. 4.1 Eqs. (48)–(60), Fig. 4; Sec. 4.2 & 5.2 Eq. (66) | `bezierEta`, `bezierElasticVal`, `bezierElastic`, `shiftedBezier`, `bezierPlastic`, `bezierDamage`, `not_bezierElastic_lt_deltaP_fig4`, `sec4_*_repaired`, `powerInterpUp`, `powerInterpDown`, `twoMaterial_interp_strictConvexOn` |
| [`Constitutive.lean`](Papers/arxiv_2207_09678/Constitutive.lean) | 1104 | Sec. 2.1 Eqs. (2)–(8), line 147 | `elasticEnergy`, `cauchyStress`, `hasGradientAt_elasticEnergy_strain`, `normalizedMisesStress`, `plasticFlowDir`, `plasticPotential`, `plasticRatePot`, `rateIndepDamageRatePot`, `tendsto_*_atTop`, `mem_subdifferential_*` |
| [`ForwardVariational.lean`](Papers/arxiv_2207_09678/ForwardVariational.lean) | 888 | Sec. 2.1 Eqs. (1), (9)–(11); Sec. 3.1.1 Eqs. (16)–(18) | `admissibleDispDirichlet`, `admissibleDamageDirichlet`, `incrementalEnergy`, `incrementalAction`, `weakMomentumResidual_eq_zero_of_action_stationary`, `admm_split_equivalence`, `unitBall3D`, `table1_unitBall3D_forward_variational_nonvacuity` |
| [`ForwardNumerics.lean`](Papers/arxiv_2207_09678/ForwardNumerics.lean) | 801 | Sec. 3.1.2 Eqs. (19)–(33) | `dispMassMatrix`, `posDef_dispMassMatrix`, `dispForce`, `unitBall3D_dispMassAndTraction_counterexample`, `IsBackwardEulerPlasticStep`, `existsUnique_isBackwardEulerPlasticStep`, `forwardAdmmStep1`, `damageGlobalMatrix`, `posDef_damageGlobalMatrix`, `isAdmmFixedPoint_iff_kkt`, `updateAdmmPenalty` |
| [`SecondDerivatives.lean`](Papers/arxiv_2207_09678/SecondDerivatives.lean) | 553 | Sec. 2.2 Eqs. (13)–(15); Sec. 3.2.2 Eqs. (38)–(47); App. A | `elasticTangentCLM`, `cauchyStressDerivDamage`, `elasticEnergyDeriv2Damage`, `flowNormalProjector`, `plasticFlowDerivStrainCLM`, `flowNormalProjector_idempotent`, `hardeningStressDeriv`, `plasticRateDeriv2` |
| [`AdjointIBP.lean`](Papers/arxiv_2207_09678/AdjointIBP.lean) | 324 | App. A Eqs. (69)–(74) | `historyBoundaryTerm`, `integral_history_ibp`, `integral_plasticHistory_ibp`, `integral_inner_deriv_cancel`, `integral_inner_second_deriv_ibp`, `symmStrain`, `spatialDiv`, `setIntegral_mul_neg_spatialDiv_eq_inner_gradient`, `setIntegral_selfAdjoint_div_grad` |
| [`AdjointSensitivity.lean`](Papers/arxiv_2207_09678/AdjointSensitivity.lean) | 778 | Sec. 2.2 Eqs. (12)–(15); App. A Eqs. (67)–(70), (73)–(74) | `damageResidualDa`, `augmentedIntegrand`, `sensitivityIntegrand`, `adjointDispStress`, `adjointPlasticMomentum`, `adjointPlasticStrainRHS`, `adjointDamageMomentum`, `adjointDamageRHS`, `adjoint_plasticHardening_variation_cancel`, `continuous_adjoint_sensitivity_cancellation` |
| [`AdjointErrataAndMinimization.lean`](Papers/arxiv_2207_09678/AdjointErrataAndMinimization.lean) | 714 | Sec. 2.2 Eq. (14b), Sec. 3.2.1 Eqs. (34a)–(34c), App. A–B Eqs. (69)–(83) | `adjointPlasticMomentumLiteral`, `table1_literal_adjoint_counterexample_and_repair`, `adjoint_admm_split_equivalence`, `adjoint_admm_eq34b_weak_eq_eq14d`, `adjointDamageQuadStiff`, `appBMinLocalDensity`, `appBSaddleIntegrandRepaired`, `hasFDerivAt_appBSaddleGlobalEnergy_z`, `appB_errata_counterexamples_and_repairs` |
| [`AdjointNumerics.lean`](Papers/arxiv_2207_09678/AdjointNumerics.lean) | 788 | Sec. 3.2.2 Eqs. (35)–(47); App. B Eq. (83) | `backwardHalfVel`, `backwardDispPrev`, `adjointDispForce`, `dispMassMatrix_mulVec_eq_adjointDispForce_iff`, `adjointAdmmStep1`, `eq39_missing_dt_counterexample_and_repair`, `isAdjointAdmmFixedPoint_iff_kkt`, `inv_add_smul_flowNormalProjector`, `IsAdjointPlasticStep`, `existsUnique_isAdjointPlasticStep` |
| [`ExamplesAndBenchmarks.lean`](Papers/arxiv_2207_09678/ExamplesAndBenchmarks.lean) | 795 | Secs. 3.1.3, 3.3, 5.1–5.2 Eqs. (61)–(66), Tables 1–2, Figs. 5, 7–11 | `bochnerSobolevNorm`, `densityFilterMatrix`, `filteredDesign_transpose_sensitivity`, `hasFDerivAt_comp_filteredDesign`, `concaveObjPenalty`, `blastObjective`, `blastSpatialProfile`, `triangularBlastPulse`, `solidVoidContinuation`, `asymmetricContactEnergy`, `amplifiedStrongToughComposite`, `benchmarks_joint_nonvacuity` |
| [`arxiv-2207.09678.lean`](Papers/arxiv_2207_09678/) | 52 | Root export module | Re-exports all 11 leaf modules above |
