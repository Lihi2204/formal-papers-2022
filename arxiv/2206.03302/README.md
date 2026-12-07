# Lean 4 Formalization of `arXiv:2206.03302v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Andronikos Paliathanasis, *"Analytic solution and Noether symmetries for the hyperbolic inflationary model in the Jordan frame"* (`arXiv:2206.03302v1`, `Universe 8, 325 (2022)`).

## Source & Attribution

- **Title**: *Analytic solution and Noether symmetries for the hyperbolic inflationary model in the Jordan frame*
- **Author(s)**: Andronikos Paliathanasis
- **Copyright**: Copyright © 2022 Andronikos Paliathanasis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.03302 (`arXiv:2206.03302v1`); DOI: https://doi.org/10.3390/universe8060325; Universe 8, 325 (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Summary

All definitions, variational derivations, Noether point symmetries, first integrals, Liouville integrability and superintegrability proofs, and closed-form cosmological solutions across Sections 2, 3, and 4 of `arXiv:2206.03302v1` are formalized in Lean 4 with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section 5 (*Conclusions*, lines 677–708 of `main.tex`) is a prose summary containing no formalizable mathematical claims.

During formalization, several typographical and algebraic discrepancies were identified in the compiled LaTeX source equations (field equations, symmetry coefficients, conservation laws, Model A reduced parameters/solutions, and Model B parameters/power-law solutions/acceleration intervals). Each literal discrepancy is refuted by an explicit verified counterexample theorem, sharply repaired, and documented under `## Formalization Notes` below.

The formalization builds on canonical shared foundations for spatially flat Generalized Robertson–Walker warped-product spacetimes (`PaperLib.Geometry.RobertsonWalker.Ricci`), action principles and Noether's theorem (`TauCeti.Geometry.Symplectic.Hamiltonian.{LagrangianAction,EulerLagrange,Noether}`), and symplectic Poisson brackets, regular points, and Liouville integrability (`TauCeti.Geometry.Manifold.RegularValue.Open`, `TauCeti.Geometry.Symplectic.{Manifold.Opens,Hamiltonian.Standard,Hamiltonian.Integrable}`).

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2206_03302.lean` | Public re-export module for all 12 submodules |
| [`Papers/arxiv_2206_03302/Defs.lean`](Papers/arxiv_2206_03302/Defs.lean) | FLRW metric (`flrwMetric`), `positiveConfigDomain`, `positivePhaseSpace`, `jordanLagrangian`, `jordanEnergy`, `minisuperspaceMatrix`, derivatives, `hubble`, `effEoS` |
| [`Papers/arxiv_2206_03302/FieldEquations.lean`](Papers/arxiv_2206_03302/FieldEquations.lean) | Section 2 constraint & field equations, stationary action ↔ Euler–Lagrange equivalence, energy conservation, Eq. (2) & `\phi`-equation (Eq. (5)) errata |
| [`Papers/arxiv_2206_03302/NoetherFramework.lean`](Papers/arxiv_2206_03302/NoetherFramework.lean) | Dynamical vector field `A`, prolongations `X^{[1]}, X^{[2]}`, `[X^{[1]}, A]` Lie-bracket lemma, time-dependent Noether theorem |
| [`Papers/arxiv_2206_03302/NoetherSymmetries.lean`](Papers/arxiv_2206_03302/NoetherSymmetries.lean) | Model B exponents (`modelBKappa`, `beta1`, `beta2`), Proposition 1 generators `X_1, X_2, X_3, X_4, \bar{X}_3, \bar{X}_4, X_5`, `isNoetherSymmetry` proofs |
| [`Papers/arxiv_2206_03302/NoetherErrata.lean`](Papers/arxiv_2206_03302/NoetherErrata.lean) | Fréchet derivative API and `isNoetherSymmetry` counterexamples for literal Proposition 1 `X_4`, `\bar{X}_3`, `\bar{X}_4`, `X_5` |
| [`Papers/arxiv_2206_03302/NoetherConservation.lean`](Papers/arxiv_2206_03302/NoetherConservation.lean) | Proposition 2 conservation laws (`I(X_1)`..`I(X_5)`), Euler–Lagrange conservation theorems, and literal Proposition 2 counterexamples |
| [`Papers/arxiv_2206_03302/Integrability.lean`](Papers/arxiv_2206_03302/Integrability.lean) | Minisuperspace inverse matrix, Legendre transform, `jordanSymplecticForm`, Poisson involution, `IsIntegrableSystem`, and superintegrability |
| [`Papers/arxiv_2206_03302/ModelA.lean`](Papers/arxiv_2206_03302/ModelA.lean) | Model A (`\kappa = 1/2, \lambda = 1`) normal coordinates (`\Phi = a³ φ`), Lagrangian, field-equation equivalence, reduced ODEs, `Ī₀`, errata |
| [`Papers/arxiv_2206_03302/ModelASpecialSolutions.lean`](Papers/arxiv_2206_03302/ModelASpecialSolutions.lean) | Model A (`Φ₁ Φ₂ = 0`) special-case solutions, `H₀ = 0` de Sitter branch, `w_eff → -1` limits, erratum |
| [`Papers/arxiv_2206_03302/ModelAGeneralSolutions.lean`](Papers/arxiv_2206_03302/ModelAGeneralSolutions.lean) | Model A (`Φ₁ Φ₂ ≠ 0`) general Hubble and closed-form solutions (all sign branches), Section 2/EL realization, `w_eff → -1`, erratum |
| [`Papers/arxiv_2206_03302/ModelB.lean`](Papers/arxiv_2206_03302/ModelB.lean) | Model B (`\kappa = √(3(3+2ω_BD))/4 + 3/4, \lambda = 2\kappa`) normal coordinates (`Ξ = φ a^γ`), Lagrangian, field-equation equivalence, errata |
| [`Papers/arxiv_2206_03302/ModelBSolutions.lean`](Papers/arxiv_2206_03302/ModelBSolutions.lean) | Model B conservation law `\tilde{I}_1` (`\simeq I(\bar{X}_3)`), exact power-law solutions, `w_eff`, cosmic acceleration characterization, errata |

## Source-to-Lean Correspondence

- **Section 2 (*Field equations*, lines 171–244)**:
  - FLRW metric (Eq. (1), lines 178–181): `flrwMetric`, `signature_flrwMetric`, `scalarCurvature_flrwWarpedBase`, `scalarCurvature_flrwMetric`.
  - Action integrand integration by parts (Eq. (2) → Eq. (7), lines 185–229): `actionIntegrand_eq_jordanLagrangian_add_deriv`, `actionIntegrand_flrwMetric_eq_jordanLagrangian_add_deriv`, `erratum_actionIntegrand_bb01_literal_false`, `jordanLagrangian`, `jordanPowerLagrangian`, `minisuperspaceMatrix`, `det_minisuperspaceMatrix`.
  - Constraint (Eq. (3), lines 198–202) and field equations (Eqs. (4)–(6), lines 204–216): `hamiltonianConstraintEq_iff_jordanEnergy_eq_zero`, `isActionStationary_jordanLagrangian_iff_eulerLagrange`, `eulerLagrange_jordanLagrangian_iff`, `hamiltonianConstraintEq_preserved_of_eulerLagrange`, `scalarPhiFieldEqRepaired`, `erratum_scalarPhiEq_literal_false`.
- **Section 3 (*Noether symmetries and conservation laws*, lines 245–430)**:
  - General prolongations & Noether's theorem (Eqs. (9)–(18), lines 253–340): `dynamicalVectorField`, `firstProlongationVF`, `secondProlongationAcc`, `isPointSymmetry`, `lieBracketFirstProlongation_dynamical`, `isNoetherSymmetry`, `noetherIntegral`, `hasDerivAt_noetherIntegral`, `noetherIntegral_eq_of_eulerLagrange`.
  - Proposition 1 (lines 349–373): `isNoetherSymmetry_X1`, `isNoetherSymmetry_X2`, `isNoetherSymmetry_X3`, `isNoetherSymmetry_X4Repaired`, `isNoetherSymmetry_X3BarRepaired`, `isNoetherSymmetry_X4BarRepaired`, `isNoetherSymmetry_X5Repaired`, and counterexamples `erratum_X4Literal_false`, `erratum_X3BarLiteral_false`, `erratum_X4BarLiteral_false`, `erratum_X5Literal_false`.
  - Proposition 2 (Eqs. (22)–(26), lines 375–416): `prop2IX1`–`prop2IX5Repaired`, `noetherIntegral_X1_eq`–`noetherIntegral_X5Repaired_eq`, conservation theorems `*_conserved_of_fieldEqs`, and counterexamples `erratum_prop2KappaLiteral_ne`, `erratum_prop2IX4Literal_false`, `erratum_prop2IX3BarLiteral_false`, `erratum_prop2IX4BarLiteral_false`, `erratum_prop2IX5Literal_false`.
  - Liouville integrability and superintegrability (lines 419–429): `jordanSymplecticForm`, `modelA_isIntegrableSystem`, `modelB_isIntegrableSystem`, `modelA_superintegrable`, `modelB_superintegrable`.
- **Section 4.1 (*Model A*, lines 443–574)**:
  - Normal coordinates & Lagrangian (Eqs. (28)–(29), lines 445–460): `modelACoord`, `modelAInvCoord`, `modelALagrangian`, `jordanPowerLagrangian_neg_eq_modelALagrangian`.
  - Field equations, reduced ODEs (Eqs. (35), (37)), and `Ī₀` (Eq. (40), lines 464–522): `modelA_fieldEqs_iff_original`, `modelA_eulerLagrange_of_fieldEqs`, `modelA_phiDD_of_fieldEqs`, `modelA_aDD_of_fieldEqs`, `modelA_hubbleD_of_fieldEqs`, `modelA_reducedODEs_of_fieldEqs`, `modelAConservedI0`, `modelA_conservedI0_deriv_eq_zero`, `modelA_IX2Repaired`, `modelA_conservedIX2_deriv_eq_zero`, `erratum_modelAPhiEq_literal_false`, `erratum_modelA_I_X2_literal_false`, `erratum_modelA_onePlusV0_literal_false`.
  - Closed-form solutions & de Sitter limits (Eqs. (41)–(46), lines 525–574): `modelAPhiSol`, `modelAHPlus`, `modelAAPlus`, `modelAHMinus`, `modelAAMinus`, `modelADeSitterPlus_satisfies_fieldEqs`, `modelAHSol`, `modelAHSol_satisfies_fieldEqs`, `modelA_general_solution_exists_pos`, `modelA_general_solution_exists_opp`, `modelA_general_solution_exists_negPos`, `modelA_general_solution_witness`, `tendsto_effEoS_modelAHPlus_atTop`, `tendsto_effEoS_modelAHMinus_atBot`, `tendsto_effEoS_modelAHSol_atTop`, `erratum_modelA_specialSol_literal_false`, `erratum_modelA_generalH_literal_false`.
- **Section 4.2 (*Model B*, lines 576–675)**:
  - Normal coordinates, Lagrangian & field equations (Eqs. (47)–(51), including Eq. (50) for `\ddot{\Xi}`, lines 578–626): `modelBCoord`, `modelBInvCoord`, `modelBLagrangian`, `jordanPowerLagrangian_eq_modelBLagrangian`, `modelB_fieldEqs_iff_original`, `modelB_eulerLagrange_of_fieldEqs`, `erratum_modelB_kappa_literal_false`, `erratum_modelBConstraint_literal_false`, `erratum_modelBXiEq_literal_false`, `erratum_modelBAEq_literal_false`.
  - Conservation law `\tilde{I}_1` (Eq. (52), lines 629–638): `modelBTildeI1`, `modelB_xiConservation`, `modelBTildeI1_eq_neg_div_I_X3Bar`.
  - Power-law solution, `w_eff`, and acceleration (Eqs. (53)–(58), lines 639–675): `modelBASol`, `modelBXiSol`, `modelBV0`, `modelB_powerLaw_solves_all`, `modelB_hubble_sol`, `modelB_effEoS_repaired`, `modelB_weff_lt_neg_one_third_iff`, `modelB_expanding_accel_iff`, `modelB_expanding_accel_deriv_iff`, `modelB_contracting_phantom_branch`, `erratum_modelB_powerLaw_literal_false`, `erratum_modelB_effEoS_literal_false`, `erratum_modelB_accel_literal_false`.
- **Section 5 (*Conclusions*, lines 677–708)**:
  - Prose summary only (no mathematical claims requiring formalization).

## Formalization Notes

During formalization of `main.tex` (`arXiv:2206.03302v1`, *Analytic solution and Noether symmetries for the hyperbolic inflationary model in the Jordan frame*, `Universe 8, 325 (2022)`), several typographical and algebraic discrepancies were identified across Sections 2–4. Each literal compiled expression is refuted by an explicit zero-`sorry` counterexample theorem and sharply repaired under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2206_03302`.

### 1. Section 2: Cosmological Field Equations (`main.tex:186–189, 209–212`)

- **Action integral Eq. (2) (`main.tex:186–189`)**: Paired with the `(+,-,-,-)` FLRW line element Eq. (1) (`main.tex:178–181`, where `g^{00} = +1` and `R = -6(\ddot{a}/a + (\dot{a}/a)^2)`), the literal integrand prints positive scalar kinetic signs `+\frac{1}{2}\frac{\omega_{BD}}{\phi} g^{\mu\nu}\phi_{;\mu}\phi_{;\nu} + \frac{1}{2} F^2(\phi) g^{\mu\nu}\psi_{;\mu}\psi_{;\nu}` (`+\frac{\omega_{BD}}{2\phi}\dot{\phi}^2 + \frac{1}{2} F^2(\phi)\dot{\psi}^2`), conflicting with the point-like Lagrangian Eq. (7) (`main.tex:225–229`) and field equations Eqs. (3)–(6) (which correspond to `-\frac{\omega_{BD}}{2\phi}\dot{\phi}^2 - \frac{1}{2} F^2(\phi)\dot{\psi}^2`).
  - **Refutation & repair**: [`Papers/arxiv_2206_03302/FieldEquations.lean`](Papers/arxiv_2206_03302/FieldEquations.lean) refutes the literal positive-kinetic-sign integration-by-parts identity on a smooth positive FLRW spacetime in `Papers.arxiv_2206_03302.erratum_actionIntegrand_bb01_literal_false`, and proves the repaired integration-by-parts identity from `flrwMetric.scalarCurvature` to `jordanLagrangian` up to `d/dt(3 a^2 \phi \dot{a})` in `Papers.arxiv_2206_03302.actionIntegrand_flrwMetric_eq_jordanLagrangian_add_deriv`.
- **Compiled `\phi` field equation Eq. (5) (`main.tex:209–212`)**: Prints `-\frac{1}{2}(\dot{\phi}/\phi)^2` instead of `-\frac{1}{2}\dot{\phi}^2/\phi` inside the `\omega_{BD}` coefficient, and `+6 H^2 \phi + \phi(3\dot{H} + \dots)` instead of `-6 H^2 \phi + \phi(-3\dot{H} + \dots)`.
  - **Refutation & repair**: [`Papers/arxiv_2206_03302/FieldEquations.lean`](Papers/arxiv_2206_03302/FieldEquations.lean) refutes the literal equation on an explicit smooth exponential Euler–Lagrange and Hamiltonian-constraint solution in `Papers.arxiv_2206_03302.erratum_scalarPhiEq_literal_false`, and establishes full equivalence between the vector Euler–Lagrange equation and the repaired equation `scalarPhiFieldEqRepaired` in `Papers.arxiv_2206_03302.eulerLagrange_jordanLagrangian_iff`.

### 2. Section 3: Dynamical Vector Field & Proposition 1 (`main.tex:295–296, 356–373`)

- **Dynamical vector field Eq. (15) (`main.tex:295–296`)**: Prints `\partial_{\mathbf{y}}` instead of `\partial_{\dot{\mathbf{y}}}` on the velocity-derivative component `\omega(t,\mathbf{y},\dot{\mathbf{y}})`.
  - **Formalization note**: `Papers.arxiv_2206_03302.dynamicalVectorField` in [`Papers/arxiv_2206_03302/NoetherFramework.lean`](Papers/arxiv_2206_03302/NoetherFramework.lean) places `\omega(t, x)` in the velocity slot `(1, x.2, \omega t x)`, matching `[X^{[1]}, A]` in `Papers.arxiv_2206_03302.lieBracketFirstProlongation_dynamical`.
- **Proposition 1, `X_4` (`main.tex:356–358`)**: Prints `\frac{2}{F_0^2}\ln(a/\phi^{1+\omega_{BD}})\partial_\psi` instead of `\frac{1}{F_0^2}\ln(a/\phi^{1+\omega_{BD}})\partial_\psi`.
  - **Refutation & repair**: `Papers.arxiv_2206_03302.erratum_X4Literal_false` ([`Papers/arxiv_2206_03302/NoetherErrata.lean`](Papers/arxiv_2206_03302/NoetherErrata.lean)); repaired in `symX4Repaired_q` and `isNoetherSymmetry_X4Repaired` ([`Papers/arxiv_2206_03302/NoetherSymmetries.lean`](Papers/arxiv_2206_03302/NoetherSymmetries.lean)).
- **Proposition 1, `\bar{X}_3` (`main.tex:360–365`)**: Prints `-\frac{6}{\sqrt{3(3+2\omega_{BD})}}\frac{\phi}{a}\partial_\phi` instead of `-\frac{6}{3+\sqrt{3(3+2\omega_{BD})}}\frac{\phi}{a}\partial_\phi`.
  - **Refutation & repair**: `Papers.arxiv_2206_03302.erratum_X3BarLiteral_false` ([`Papers/arxiv_2206_03302/NoetherErrata.lean`](Papers/arxiv_2206_03302/NoetherErrata.lean)); repaired in `symX3BarRepaired_q` and `isNoetherSymmetry_X3BarRepaired` ([`Papers/arxiv_2206_03302/NoetherSymmetries.lean`](Papers/arxiv_2206_03302/NoetherSymmetries.lean)).
- **Proposition 1, `\bar{X}_4` (`main.tex:365–369`)**: Prints `\partial_\alpha` for `\partial_a`, omits `\frac{6}{3+\sqrt{3(3+2\omega_{BD})}}` in `\partial_\phi`, and prints `8` instead of `\frac{24}{3+\sqrt{3(3+2\omega_{BD})}}` in the `\partial_\psi` coefficient.
  - **Refutation & repair**: `Papers.arxiv_2206_03302.erratum_X4BarLiteral_false` ([`Papers/arxiv_2206_03302/NoetherErrata.lean`](Papers/arxiv_2206_03302/NoetherErrata.lean)); repaired in `symX4BarRepaired_q` and `isNoetherSymmetry_X4BarRepaired` ([`Papers/arxiv_2206_03302/NoetherSymmetries.lean`](Papers/arxiv_2206_03302/NoetherSymmetries.lean)).
- **Proposition 1, `X_5` (`main.tex:370–373`)**: Prints `-\frac{\sqrt{3(3+2\omega_{BD})}+1}{4 F_0^2}\psi\partial_\psi` instead of `(\frac{1}{2}-\kappa)\psi\partial_\psi`.
  - **Refutation & repair**: `Papers.arxiv_2206_03302.erratum_X5Literal_false` ([`Papers/arxiv_2206_03302/NoetherErrata.lean`](Papers/arxiv_2206_03302/NoetherErrata.lean)); repaired in `symX5Repaired_q` and `isNoetherSymmetry_X5Repaired` ([`Papers/arxiv_2206_03302/NoetherSymmetries.lean`](Papers/arxiv_2206_03302/NoetherSymmetries.lean)).

### 3. Section 3: Proposition 2 Conservation Laws (`main.tex:383–416`)

- **Model B coupling parameter `\kappa` (`main.tex:393`)**: Prints `\kappa = \frac{\sqrt{3(3+2\omega_{BD})}}{2} + \frac{3}{4}` instead of `\frac{\sqrt{3(3+2\omega_{BD})}}{4} + \frac{3}{4}`.
  - **Refutation**: `Papers.arxiv_2206_03302.erratum_prop2KappaLiteral_ne` ([`Papers/arxiv_2206_03302/NoetherConservation.lean`](Papers/arxiv_2206_03302/NoetherConservation.lean)).
- **Sign convention for `I(X_3)` (Eq. (22), `main.tex:383–384`)**: Eq. (22) equals `+\partial_{\dot{q}}\mathcal{L}(\eta_{X_3}) = -I_{\mathrm{Noether}}(X_3)` rather than the Eq. (18) sign `-\partial_{\dot{q}}\mathcal{L}(\eta)` used for `I(X_2)`; both signs are conserved (`noetherIntegral_X3_eq` and `prop2IX3_conserved_of_fieldEqs`).
- **`I(X_4)` (Eq. (23), `main.tex:387–390`)**: Uses the factor `2` from literal `X_4` and combines opposite sign conventions between the `(a,\phi)` momenta and the `\dot{\psi}` term (`+2 a^3 \phi^{2\kappa}\dot{\psi}\ln(\dots)`).
  - **Refutation & repair**: `Papers.arxiv_2206_03302.erratum_prop2IX4Literal_false` shows non-conservation along a smooth positive solution (`ω_BD = -7/3, F₀ = 3, V₀ = 0`); repaired in `prop2IX4Repaired` and `prop2IX4Repaired_conserved_of_fieldEqs` ([`Papers/arxiv_2206_03302/NoetherConservation.lean`](Papers/arxiv_2206_03302/NoetherConservation.lean)).
- **`I(\bar{X}_3)` (Eq. (24), `main.tex:396–399`)**: Uses `6/\sqrt{3(3+2\omega_{BD})}` instead of `6/(3+\sqrt{3(3+2\omega_{BD})})`.
  - **Refutation & repair**: `Papers.arxiv_2206_03302.erratum_prop2IX3BarLiteral_false`; repaired in `prop2IX3BarRepaired` and `prop2IX3BarRepaired_conserved_of_fieldEqs` ([`Papers/arxiv_2206_03302/NoetherConservation.lean`](Papers/arxiv_2206_03302/NoetherConservation.lean)).
- **`I(\bar{X}_4)` (Eq. (25), `main.tex:402–407`)**: Omits `6/(3+\sqrt{3(3+2\omega_{BD})})` on the `3a\dot{a} - (\omega_{BD}/\phi)a^2\dot{\phi}` term, writes `8` instead of `24/(3+\sqrt{3(3+2\omega_{BD})})` in the `\dot{\psi}` coefficient, and flips the relative sign on the `\dot{\psi}` term.
  - **Refutation & repair**: `Papers.arxiv_2206_03302.erratum_prop2IX4BarLiteral_false`; repaired in `prop2IX4BarRepaired` and `prop2IX4BarRepaired_conserved_of_fieldEqs` ([`Papers/arxiv_2206_03302/NoetherConservation.lean`](Papers/arxiv_2206_03302/NoetherConservation.lean)).
- **`I(X_5)` (Eq. (26), `main.tex:412–415`)**: Omits `a^3 F_0^2` and prints `-(\sqrt{3(3+2\omega_{BD})}+1)/4` instead of `(1/2 - \kappa) a^3 F_0^2` (under the Eq. (18) sign).
  - **Refutation & repair**: `Papers.arxiv_2206_03302.erratum_prop2IX5Literal_false`; repaired in `prop2IX5Repaired` and `prop2IX5Repaired_conserved_of_fieldEqs` ([`Papers/arxiv_2206_03302/NoetherConservation.lean`](Papers/arxiv_2206_03302/NoetherConservation.lean)).

### 4. Section 4.1: Model A (`main.tex:476, 488, 491, 495, 500, 507, 526, 534, 540, 550, 556, 564`)

- **Model A `\Phi`-equation (Eq. (32), `main.tex:476`)**: Prints `6(1 + \omega_{BD} a)\ddot{a}` instead of `6(1 + \omega_{BD}) a\ddot{a}`.
  - **Refutation & repair**: `Papers.arxiv_2206_03302.erratum_modelAPhiEq_literal_false`; repaired in `modelAPhiEqRepaired` ([`Papers/arxiv_2206_03302/ModelA.lean`](Papers/arxiv_2206_03302/ModelA.lean)).
- **Reduced `I(X_2)` (Eq. (34), `main.tex:488`)**: Prints `I(X_2) = \Phi\dot{\psi}` omitting the coupling factor `F_0^2`.
  - **Refutation & repair**: `Papers.arxiv_2206_03302.erratum_modelA_I_X2_literal_false`; repaired in `modelA_IX2Repaired` ([`Papers/arxiv_2206_03302/ModelA.lean`](Papers/arxiv_2206_03302/ModelA.lean)).
- **Factor `(1 + V_0)` in reduced ODEs and solutions (Eqs. (35)–(38), (41)–(46), `main.tex:491, 495, 500, 507, 526, 534, 540, 550, 556, 564`)**: Prints `(1 + V_0)` instead of `2 V_0` in `\ddot{\Phi}`, `\ddot{a}`, `\dot{H}`, `\Omega`, special-case `H(t)`, `\ln a(t)`, `w_{eff}`, and general `H(t)`.
  - **Refutation & repair**: `Papers.arxiv_2206_03302.erratum_modelA_onePlusV0_literal_false` ([`Papers/arxiv_2206_03302/ModelA.lean`](Papers/arxiv_2206_03302/ModelA.lean)); repaired in `modelAOmega` and `modelA_reducedODEs_of_fieldEqs`.
- **Special-case `\ln a(t)` (Eq. (43), `main.tex:540–542`)**: Omits the integration constant `H_0` on `\frac{H_0}{\Omega} e^{\pm \Omega t}` and uses `1 + V_0` instead of `2 V_0`. (For `\Phi_2 = 0`, `H_+(t) = C + H_0 e^{-\Omega t}` and `\ln a_+(t) = \ln a_0 + C t - \frac{H_0}{\Omega} e^{-\Omega t}` [bottom signs `+ / -`]; for `\Phi_1 = 0`, `H_-(t) = -C + H_0 e^{+\Omega t}` and `\ln a_-(t) = \ln a_0 - C t + \frac{H_0}{\Omega} e^{+\Omega t}` [top signs `- / +`], where `C = \frac{1+\omega_{BD}}{4+3\omega_{BD}}\Omega`.)
  - **Refutation & repair**: `Papers.arxiv_2206_03302.erratum_modelA_specialSol_literal_false`; repaired in `modelAHPlus`, `modelAAPlus`, `modelAHMinus`, `modelAAMinus` ([`Papers/arxiv_2206_03302/ModelASpecialSolutions.lean`](Papers/arxiv_2206_03302/ModelASpecialSolutions.lean)).
- **General `H(t)` formula (Eq. (46), `main.tex:564–567`)**: Omits the factor `(1 + \omega_{BD})(\Phi_1 e^{2\Omega t} - \Phi_2)` from the numerator of the first term and uses `1 + V_0`.
  - **Refutation & repair**: `Papers.arxiv_2206_03302.erratum_modelA_generalH_literal_false`; repaired in `modelAHSol`, `modelA_reducedODE_modelAHSol`, and `modelAHSol_satisfies_fieldEqs` ([`Papers/arxiv_2206_03302/ModelAGeneralSolutions.lean`](Papers/arxiv_2206_03302/ModelAGeneralSolutions.lean)).

### 5. Section 4.2: Model B (`main.tex:580, 603, 606, 613–626, 642–656, 665, 672–673`)

- **Model B coupling parameter `\kappa` (`main.tex:580`)**: Prints `\kappa = \frac{\sqrt{3(3+2\omega_{BD})}}{2} + \frac{3}{4}` instead of `\frac{\sqrt{3(3+2\omega_{BD})}}{4} + \frac{3}{4}` (which matches the exponents in Eq. (48), lines 591–593).
  - **Refutation & repair**: `Papers.arxiv_2206_03302.erratum_modelB_kappa_literal_false`; repaired in `modelBKappa` ([`Papers/arxiv_2206_03302/ModelB.lean`](Papers/arxiv_2206_03302/ModelB.lean), [`Papers/arxiv_2206_03302/NoetherSymmetries.lean`](Papers/arxiv_2206_03302/NoetherSymmetries.lean)).
- **Model B constraint sign (Eq. (49), `main.tex:603`)**: Prints `+ V_0 \Xi^{(3+s)/2}` instead of `- V_0 \Xi^{(3+s)/2}` (`E_H = 0`).
  - **Refutation & repair**: `Papers.arxiv_2206_03302.erratum_modelBConstraint_literal_false`; repaired in `modelBConstraintRepaired` ([`Papers/arxiv_2206_03302/ModelB.lean`](Papers/arxiv_2206_03302/ModelB.lean)).
- **Model B `\ddot{\Xi}` equation Eq. (50) (`main.tex:606`)**: Omits the leading minus sign on the right-hand side.
  - **Refutation & repair**: `Papers.arxiv_2206_03302.erratum_modelBXiEq_literal_false`; repaired in `modelBXiEqRepaired` ([`Papers/arxiv_2206_03302/ModelB.lean`](Papers/arxiv_2206_03302/ModelB.lean)).
- **Model B `\ddot{a}` equation (Eq. (51), `main.tex:613–626`)**: Omits the `-\frac{1}{2} F_0^2 \dot{\psi}^2` contribution in the `V_0` numerator, doubles the `V_0` coefficient, and misstates the coefficients of `\dot{a}\dot{\Xi}/\Xi` and `a(\dot{\Xi}/\Xi)^2`.
  - **Refutation & repair**: `Papers.arxiv_2206_03302.erratum_modelBAEq_literal_false`; repaired in `modelBAEqRepaired` ([`Papers/arxiv_2206_03302/ModelB.lean`](Papers/arxiv_2206_03302/ModelB.lean)).
- **Power-law `\Xi(t)` and `V_0` formulas (Eqs. (53), (55), `main.tex:642–656`)**: In `\Xi(t)`, prints `\sqrt{3+2\omega_{BD}}` instead of `\sqrt{3(3+2\omega_{BD})}` inside `\omega_{BD}(2 + \dots)` and includes an uncompensated constant base factor `(3 + s + \omega_{BD}(2 + s))^q` mismatched with `V_0`; in `V_0`, misplaces the closing parenthesis inside `(13 + 9\omega_{BD} + s \Xi_0^{-(1+s)/2})`.
  - **Refutation & repair**: `Papers.arxiv_2206_03302.erratum_modelB_powerLaw_literal_false`; repaired in `modelBXiSol`, `modelBV0`, and `modelB_powerLaw_solves_all` ([`Papers/arxiv_2206_03302/ModelBSolutions.lean`](Papers/arxiv_2206_03302/ModelBSolutions.lean)).
- **Effective equation of state `w_{eff}` (Eq. (57), `main.tex:665`)**: Prints `22(4 + 3\omega_{BD})` instead of `2(4 + 3\omega_{BD})` in the numerator.
  - **Refutation & repair**: `Papers.arxiv_2206_03302.erratum_modelB_effEoS_literal_false`; repaired in `modelB_effEoS_repaired` ([`Papers/arxiv_2206_03302/ModelBSolutions.lean`](Papers/arxiv_2206_03302/ModelBSolutions.lean)).
- **Cosmic acceleration interval (Eq. (58), `main.tex:672–673`)**: Consequences of the `22` typo yield `(-(\sqrt{33}+17)/16, (6/841)(\sqrt{22}-188))`, which captures only `(-4/3, (6/841)(\sqrt{22}-188))` and excludes the expanding accelerating values `(-3/2, 2 - 2\sqrt{3}) \cup [(6/841)(\sqrt{22}-188), \infty)` (e.g., `\omega_{BD} = 0`), while erroneously including the contracting phantom branch `(-(17+\sqrt{33})/16, -4/3)` (`p < 0`, `H < 0`) and the singular point `\omega_{BD} = -4/3`.
  - **Refutation & repair**: `Papers.arxiv_2206_03302.erratum_modelB_accel_literal_false`; repaired in `modelB_weff_lt_neg_one_third_iff`, `modelB_expanding_accel_iff`, `modelB_expanding_accel_deriv_iff`, and `modelB_contracting_phantom_branch` ([`Papers/arxiv_2206_03302/ModelBSolutions.lean`](Papers/arxiv_2206_03302/ModelBSolutions.lean)).
