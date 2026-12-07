# Borel Summability for Nonlinear Differential Systems on Characteristic Domains (`arXiv:2201.04526v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nikita Nikolaev's paper
*Borel Summability for Nonlinear Differential Systems on Characteristic Domains*
(`arXiv:2201.04526v4`, `project.tex`, 4 November 2026).

## Source & Attribution

- **Title**: *Borel Summability for Nonlinear Differential Systems on Characteristic Domains*
- **Author(s)**: Nikita Nikolaev
- **Copyright**: Copyright © 2022 Nikita Nikolaev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.04526 (`arXiv:2201.04526v4`); arXiv math.CA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Coverage Table

Every compiled definition, lemma, proposition, theorem, and example in `project.tex` (`arXiv:2201.04526v4`) is formalized in `namespace Papers.arxiv_2201_04526`:

| Paper Item (`project.tex`, `arXiv:2201.04526v4`) | Lean Declarations | Module | Status |
|---|---|---|---|
| Definition 1 (, `project.tex:153-163`) | `HasLocallyUniformAsymptoticExpansion` | `FormalComposition.lean` | Faithful |
| Definition 2 (, `project.tex:197-210`) | `IsSingularlyPerturbedSystem`, `IsFormalSolution` | `FormalComposition.lean` | Faithful |
| Definition 3 (, `project.tex:219-225`) | `IsRegularPoint` | `FormalComposition.lean` | Faithful |
| Proposition 1 (, `project.tex:231-280`) | `formal_existence_and_uniqueness`, `formal_existence_and_uniqueness_of_asymptotic` | `FormalPerturbation.lean` | Faithful |
| Definition 4 (, `project.tex:287-305`) | `HasUniformGevrey1Param`, `HasUniformGevrey1Expansion` | `GevreyResummation.lean` | Faithful |
| Theorem 1 (, `project.tex:308-320`) | `nevanlinna_uniqueness_param`, `nevanlinna_uniqueness_param_prod` | `GevreyResummation.lean` | Faithful |
| Definition 5 (, `project.tex:328-347`) | `IsUniformlyBorelSummable`, `IsLocallyUniformlyBorelSummable`, `borelResummation` | `BorelResummation.lean` | Faithful |
| Definition 6 (, `project.tex:356-368`) | `IsNormalForm` | `NormalForm.lean` | Faithful |
| Lemma 1 (, `project.tex:374-419`) | `lemma1_normalForm_reduction`, `exists_local_holomorphic_diagonalization` | `NormalForm.lean` | Faithful |
| Definition 7 (, `project.tex:427-448`) | `IsNormalisedSystem` | `NormalisedSystemDefs.lean` | Faithful |
| Lemma 2 (, , `project.tex:454-500`) | `lemma2_normalised_reduction`, `hasUniformGevrey1Param_normalisedReductionLift_borelDisc` | `NormalisedSystem.lean` | Faithful |
| Definition 8 (, `project.tex:541-565`) | `IsForwardTrajectory`, `IsForwardInvariantDomain`, `IsCommonForwardInvariantDomain` | `CharacteristicFlow.lean` | Faithful |
| Theorem 2 (, `project.tex:576-745`) | `exact_common_forward_invariant_existence_and_uniqueness` | `CharacteristicResummation.lean` | Faithful |
| Theorem 3 (, `project.tex:751-795`) | `exact_domains_adapted_to_coupling` | `CharacteristicResummation.lean` | Faithful |
| Example 1 (, `project.tex:802-830`) | `ex1_domains_adapted_resummation`, `ex1_G1_unbounded_on_U2` | `Examples.lean` | Faithful |
| Proposition 2 (, `project.tex:840-905`) | `proposition2_analytic_criterion`, `proposition2_polynomial_criterion`, `va_uniform_bound_of_complex_flow`, `proposition2_complex_flow_criterion` | `AnalyticCriterion.lean` | Faithful |
| Example 2 (, `project.tex:908-941`) | `ex2_analytic_resummation` | `Examples.lean` | Faithful |
| Example 3 (, `project.tex:952-987`) | `ex3_borelTransform_hasSum`, `ex3_not_uniformlyBorelSummable`, `ex3_not_locallyUniformlyBorelSummable`, `ex3_no_forwardTrajectory_from_zero`, `ex3_ball_half_not_forwardInvariant` | `Examples.lean` | Faithful |
| Example 4 (, `project.tex:996-1135`) | `ex4_unique_formal_solution`, `ex4Coeff_decay_along_trajectories`, `ex4_G2_unbounded_on_common_domain`, `ex4Phi_hasSum_borelSeries`, `ex4_saddle_asymptotic`, `ex4_not_uniformlyBorelSummable_of_zero_mem`, `ex4_not_locallyUniformlyBorelSummable_of_zero_mem` | `Example4Growth.lean` | Faithful |
| Proposition 3 (, `project.tex:1143-1265`) | `painleveI_exact_existence_and_uniqueness`, `piQHat_isLocallyUniformlyBorelSummable` | `PainleveI.lean` | Faithful |

## Witnesses & Non-Vacuity

Concrete non-degenerate witnesses on proper open targets (`Y ≠ Set.univ`, `N = 2` coupled systems, and concrete PDE/ODE models) are included across the package:

- `eulerModel_asymptotic_formalSolution`, `eulerModel_isFormalSolution`, and `properOpenDomain_asymptotic_formalSolution` with `Y ≠ Set.univ` (`FormalPerturbation.lean`).
- `hasUniformGevrey1Param_laplaceTransformDir` (`GevreyResummation.lean`) and `eulerModel_isUniformlyBorelSummable` (`BorelResummation.lean`).
- `normalForm_witness_n2` (`NormalForm.lean`) and `normalisedReduction_witness_n2` (`NormalisedSystem.lean`).
- `firstQuadrant_isCommonForwardInvariantDomain` (`CharacteristicFlow.lean`), `nonvacuity_nonlinear_normalised_localGevrey` (`LocalGevreyEstimateMain.lean`), and `nonvacuity_triangular_adapted_domains` (`CharacteristicResummation.lean`).
- `proposition2_witness` (`AnalyticCriterion.lean`) and `painleveI_unitBall_nonvacuity` (`PainleveI.lean`).

## Module Overview

1. `Papers/arxiv_2201_04526.lean`: Root export module importing all 22 submodules.
2. `Papers/arxiv_2201_04526/FormalComposition.lean`: Locally uniform asymptotic expansions (Def 1), singularly perturbed differential systems & formal solutions (Def 2), regular points (Def 3), and formal composition algebra.
3. `Papers/arxiv_2201_04526/FormalPerturbation.lean`: Formal perturbative existence and uniqueness (Prop 1).
4. `Papers/arxiv_2201_04526/GevreyResummation.lean`: Uniform Gevrey-1 asymptotic expansions (Def 4), parametric Nevanlinna uniqueness (Thm 1), and Laplace transform Gevrey transfer.
5. `Papers/arxiv_2201_04526/FormalExtractionTaylor.lean`, `FormalExtractionLip.lean`, `FormalExtractionAux.lean`, `FormalExtraction.lean`: Extraction of formal solutions from holomorphic PDE/ODE solutions admitting uniform Gevrey-1 asymptotics.
6. `Papers/arxiv_2201_04526/BorelResummation.lean`: Uniform and locally uniform Borel summability (Def 5), Borel resummation operator, and the Step 3 Nevanlinna–Sokal resummation bridge.
7. `Papers/arxiv_2201_04526/NormalForm.lean`: Normal form systems (Def 6) and holomorphic diagonalization / Lemma 1.
8. `Papers/arxiv_2201_04526/LocalGevreyEstimate.lean`, `LocalGevreyEstimateMain.lean`: Step 2 shrinking-domain local uniform Gevrey-1 estimates for bounded solutions of normalised systems.
9. `Papers/arxiv_2201_04526/NormalisedSystemDefs.lean`, `NormalisedSystem.lean`: Normalised systems (Def 7), reduction Lemma 2, holomorphic extension across `ℏ = 0`, and Gevrey-1 lift.
10. `Papers/arxiv_2201_04526/CharacteristicFlow.lean`: Forward trajectories, forward-invariant domains, and common forward-invariant domains (Def 8).
11. `Papers/arxiv_2201_04526/CharacteristicResummationStep1.lean`, `CharacteristicResummation.lean`: Step 1 characteristic integral operator contraction, Theorem 2, and Theorem 3.
12. `Papers/arxiv_2201_04526/AnalyticCriterionAux.lean`, `AnalyticCriterion.lean`: Cauchy derivative/Taylor bounds, Proposition 2 (analytic and polynomial criteria), and complex-flow `V a` bounds.
13. `Papers/arxiv_2201_04526/Examples.lean`: Examples 1, 2, and 3.
14. `Papers/arxiv_2201_04526/Example4Growth.lean`: Example 4 (mixed characteristic growth, saddle-point integral asymptotic, and failure of uniform Borel summability).
15. `Papers/arxiv_2201_04526/PainleveISetup.lean`, `PainleveI.lean`: Stokes sectors, Liouville coordinate transformation, and Proposition 3 (exact perturbative solutions of Painlevé I).

## Formalization Notes

None.
