# Properties Preserved by Groupoid Equivalence (`arXiv:2203.15620v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Daniel W. van Wyk and Dana P. Williams, *"Properties preserved by groupoid equivalence"* (`arXiv:2203.15620v1`).

## Source & Attribution

- **Title**: *Properties Preserved by Groupoid Equivalence*
- **Author(s)**: Daniel W. van Wyk, Dana P. Williams
- **Copyright**: Copyright © 2022 Daniel W. van Wyk, Dana P. Williams (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.15620 (`arXiv:2203.15620v1`); arXiv math.OA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, corollaries, examples, and non-vacuity witnesses in `main.tex` (`arXiv:2203.15620v1`) are formalized in `Papers/arxiv_2203_15620/` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

- Topological groupoids build on `TauCeti.IsTopologicalGroupoid`, `Mathlib.CategoryTheory.IsGroupoid`, `CategoryTheory.InducedCategory`, `CategoryTheory.ActionCategory`, and `TauCeti.ActionGroupoid`; the Fell hyperspace for closed subgroups builds on `PaperLib.Topology.Hyperspace.Chabauty` (`TopologicalSpace.ChabautyCloseds`).
- Fiber measure systems and Haar systems build on `Mathlib`'s Riesz–Markov–Kakutani representation theorem and Haar measure on `Circle`.
- Non-degenerate concrete witnesses inhabit proper modulo isotropy groupoids with nontrivial isotropy (`Circle` isotropy over unit space `Circle`), integrable Haar systems (`ActionCategory Circle Circle` and its blow-up), groupoid twists and twist equivalences, and irrational-rotation vs. Kronecker-flow étale/non-étale equivalences.

## Formalization Notes

None.

## Module Map

| Module | Paper Coverage | Main Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2203_15620.lean` | Root entry point | Re-exports all 16 modules under `Papers.arxiv_2203_15620` |
| `FiberMeasureSystem.lean` | Blanchard fiber measure theorem & cutoffs | `ContinuousFiberSystem`, `exists_continuousFiberSystem`, `exists_proper_cutoff_of_open_surjection` |
| `Actions.lean` | Standing assumptions & Section 1 actions/equivalences | `IsOpenGroupoid`, `TopGroupoidIso`, `LeftGroupoidAction`, `RightGroupoidAction`, `GroupoidEquivalence`, `EquivalentGroupoids`, `isOpenMap_source_of_equivalence` |
| `BlowUp.lean` | Section 1 blow-up groupoids `G[X]` | `BlowUp`, `BlowUp.isOpenGroupoid`, `BlowUp.equivalence` |
| `EquivalenceComposition.lean` | Balanced-quotient composition & Theorem 1.4 | `GroupoidEquivalence.BalancedQuotient`, `GroupoidEquivalence.trans`, `equivalentGroupoids_iff_exists_blowUp_iso` |
| `ProperGroupoids.lean` | Section 2.1 proper & action groupoids | `IsProperGroupoid`, `isProperGroupoid_iff_ultrafilter`, `isProperGroupoid_iff_blowUp`, `actionGroupoid_isOpenGroupoid`, `actionGroupoid_isProperGroupoid`, `LeftGroupoidAction.ActionGroupoid` |
| `ProperCartan.lean` | Sections 2.2–2.4 Cartan, isotropy & principal groupoids | `IsCartanAction`, `IsCartanGroupoid`, `proper_and_cartan_of_equivalence`, `isCartanAction_iff_continuous_trans`, `isotropyGroupHomeomorph`, `IsPrincipalGroupoid`, `principal_cartan_of_equivalence`, `blowUp_trans_eq` |
| `Principal.lean` | Sections 3.1–3.3 topologically/essentially principal & étale groupoids | `GroupoidReduction`, `IsTopologicallyPrincipal`, `IsEssentiallyPrincipal`, `topologically_and_essentially_principal_of_equivalence`, `not_isEtaleCategory_blowUp_of_not_discreteTopology_fiber`, `isEffectiveEtaleGroupoid_iff_of_secondCountable` |
| `StronglyPrincipal.lean` | Section 3.4 discrete triviality & strongly principal groupoids | `IsDiscretelyTrivialAt`, `isDiscretelyTrivialAt_iff_of_equivalence`, `IsStronglyTopologicallyPrincipal`, `IsStronglyEssentiallyPrincipal`, `strongly_topologically_and_essentially_principal_of_equivalence` |
| `OrbitSpace.lean` | Section 4.1–4.2 orbit spaces, Fell topology & `Σ₀(G)` | `OrbitSpace`, `orbitSpaceHomeomorph`, `isMinimalGroupoid_iff_of_equivalence`, `orbitSpace_t0_t1_t2_of_equivalence`, `tendsto_chabautyCloseds_iff_ultrafilter`, `ClosedSubgroupSpace`, `HasAbelianIsotropy`, `OrbitRel` |
| `ProperModuloIsotropy.lean` | Section 4.3 continuous isotropy & properness modulo isotropy | `orbitRelAct`, `IsProperModuloIsotropy`, `tendsto_closedSubgroupSpace_blowUp_iff`, `isOpenMap_rho_and_proj`, `isContinuousIsotropyAt_iff_of_equivalence`, `properModuloIsotropy_iff_of_equivalence`, `blowUp_quotientCircleTop_isProperModuloIsotropy` |
| `HaarSystem.lean` | Section 5.1 Haar system equivalence theorem | `HaarSystem`, `HasHaarSystem`, `GroupoidEquivalence.secondCountableTopology`, `hasHaarSystem_iff_blowUp`, `hasHaarSystem_iff_of_equivalence` |
| `IntegrableGroupoids.lean` | Section 5.2 integrable groupoids | `HaarSystem.IsIntegrable`, `HasIntegrableHaarSystem`, `HaarSystem.isIntegrable_iff_of_isOpenGroupoid`, `hasIntegrableHaarSystem_iff_of_equivalence`, `integrable_of_equivalence`, `circleAction_hasIntegrableHaarSystem_and_blowUp_witness` |
| `GroupoidTwist.lean` | Section 6.1 groupoid twists & circle-action quotients | `GroupoidTwist`, `GroupoidTwist.totalSMul`, `GroupoidTwist.pullbackOfIso`, `CompatibleCircleAction`, `CircleGroupoidQuotient`, `GroupoidTwist.ofFreeCircleAction` |
| `TwistEquivalence.lean` | Section 6.2 twist equivalences & quotient equivalences | `GroupoidTwist.leftCircleSMul`, `GroupoidTwist.rightCircleSMul`, `TwistEquivalence`, `TwistEquivalence.OrbitSpace`, `TwistEquivalence.quotientEquivalence`, `TwistEquivalence.equivalentGroupoids` |
| `ImprimitivityTwist.lean` | Section 6.3 imprimitivity twist transfer & witnesses | `ImpGroupoid`, `ImpTwistGroupoid`, `inducedTwist`, `inducedTwistEquivalence`, `exists_twist_of_equivalent_twist`, `essentiallyPrincipal_twist_of_equivalence`, `exists_concrete_twistEquivalence` |
| `EtaleGroupoids.lean` | Appendix Rieffel Situation 4, irrational rotation & non-étale blow-ups | `SubgroupRightOrbit`, `SubgroupLeftOrbit`, `SubgroupEquivalence.groupoidEquivalence`, `irrationalRotation_etale_vs_nonEtale_equivalence`, `isEtaleGroupoid_of_isOpenMap_source_of_isOpen_range_unit`, `not_isEtaleCategory_blowUp_of_not_isEtaleCategory` |

## Source Correspondence

- **Preliminaries (`sec:preliminaries`)**: Definition 1.1 (`def-equivalence`) → `GroupoidEquivalence`; Lemma 1.3 (`main.tex:447–451`) → `isOpenMap_source_of_equivalence`, `isOpenMap_target_of_equivalence`, `isOpenGroupoid_of_equivalence`; Theorem 1.4 (`thm-main-tool`) → `equivalentGroupoids_iff_exists_blowUp_iso`.
- **Proper and Cartan Groupoids (`sec:prop-cart-group`)**: Example 2.1 (`ex-action-version`) → `actionGroupoid_isProperGroupoid`, `LeftGroupoidAction.ActionGroupoid`; Theorem 2.2 (`thm-proper+cartan`) → `proper_and_cartan_of_equivalence`; Lemma 2.3 (`lem-seq-proper`) → `isProperGroupoid_iff_ultrafilter`; Lemma 2.4 (`lem-proper-blow`) → `isProperGroupoid_iff_blowUp`; Lemma 2.6 (`lem-cartan-criterion`) → `isCartanAction_iff_compact_inter`; Lemma 2.7 (`lem-cartan-blow`) → `isCartanGroupoid_iff_blowUp`; Lemma 2.8 (`main.tex:675–678`) → `isCartanAction_iff_continuous_trans`; Proposition 2.9 (`prop-iso-iso`) → `isotropyGroupIso`, `isotropyGroupHomeomorph`; Corollary 2.10 (`cor-free-cartan-equi`) → `principal_cartan_of_equivalence`; Remark 2.11 (`eq:5`) → `blowUp_trans_eq`.
- **Topologically and Essentially Principal Groupoids (`sec:topol-essent-princ`)**: Definition 3.1 (`def-top-ess-prin`) → `IsTopologicallyPrincipal`, `IsEssentiallyPrincipal`; Remark 3.3 (`rem-red-prin`) → `isEssentiallyPrincipal_iff_forall_closed_invariant_reduction`; Theorem 3.4 (`thm-top-ess-prin`) → `topologically_and_essentially_principal_of_equivalence`; Lemma 3.5 (`lem-gx-top-prin`) → `isTopologicallyPrincipal_iff_blowUp`; Corollary 3.6 (`cor-gx-essen-prin`) → `isEssentiallyPrincipal_iff_blowUp`; Example 3.7 (`ex-not-etale`) → `not_isEtaleCategory_blowUp_of_not_discreteTopology_fiber`; Remark 3.8 → `isEffectiveEtaleGroupoid_iff_of_secondCountable`; Proposition 3.9 (`prop-discretely-trivial`) → `isDiscretelyTrivialAt_iff_of_equivalence`; Lemma 3.10 (`lem-discretely-trivial`) → `isDiscretelyTrivialAt_blowUp_iff`; Corollary 3.11 (`cor-discretely-trivial`) → `isDiscretelyTrivialAt_iff_subsingleton_of_equivalent_etale`; Definition 3.12 (`def-str-top-ess-prim`) → `IsStronglyTopologicallyPrincipal`, `IsStronglyEssentiallyPrincipal`; Theorem 3.14 (`thm-str-top-ess-prin`) → `strongly_topologically_and_essentially_principal_of_equivalence`.
- **Isotropy and Orbits (`sec:orbits-isotropy`)**: Remark 4.1 (`rem-iso-props`) → `hasAbelianIsotropy_iff_of_equivalence`; Proposition 4.2 (`prop-orbit-space`) → `orbitSpaceHomeomorph`, `nonempty_orbitSpaceHomeomorph_of_equivalence`; Corollary 4.3 (`cor-minimal`) → `isMinimalGroupoid_iff_of_equivalence`; Corollary 4.4 (`cor-tone-orbit-space`) → `orbitSpace_t0_t1_t2_of_equivalence`; Proposition 4.5 (`prop-cts-iso`) → `isContinuousIsotropyAt_iff_of_equivalence`; Lemma 4.6 (`lem-cts-iso`) → `isContinuousIsotropyAt_blowUp_iff`; Corollary 4.7 (`cor-cts-iso`) → `continuous_isotropy_iff_of_equivalence`; Theorem 4.8 (`thm-proper-mod-iso`) → `properModuloIsotropy_iff_of_equivalence`; Proposition 4.9 (`prop-key`) → `continuous_orbitRelAct_iff_blowUp`; Lemma 4.10 (`lem-conv`) → `tendsto_closedSubgroupSpace_blowUp_iff`; Lemma 4.11 (`lem-rho-phi-prop`) → `isOpenMap_rho_and_proj`.
- **Haar Systems and Integrable Groupoids (`sec:integrable-groupoids`)**: Theorem 5.1 (`thm-haar`) → `hasHaarSystem_iff_of_equivalence`; Proposition 5.2 (`prop-bounded-trace`) → `hasIntegrableHaarSystem_iff_of_equivalence`, `integrable_of_equivalence`.
- **Twists (`sec:t-groupoids`)**: Lemma 6.1 (`lem-muhwil`) → `CircleGroupoidQuotient`, `GroupoidTwist.ofFreeCircleAction`; Definition 6.2 → `TwistEquivalence`; Proposition 6.4 (`prop-ggp-equi`) → `TwistEquivalence.quotientEquivalence`, `TwistEquivalence.equivalentGroupoids`; Theorem 6.5 (`thm-muhwil-3.5`) → `inducedTwistEquivalence`, `exists_twist_of_equivalent_twist`; Example 6.6 (`main.tex:1613–1617`) → `essentiallyPrincipal_twist_of_equivalence`.
- **Appendix (`sec:etale`)**: Example A.1 (`ex-sit-8`) → `SubgroupEquivalence.groupoidEquivalence`, `irrationalRotation_etale_vs_nonEtale_equivalence`; Lemma A.2 (`lem-gx-converse`) → `not_isEtaleCategory_blowUp_of_not_isEtaleCategory`, `isEtaleGroupoid_blowUp_iff_of_isLocalHomeomorph`.
