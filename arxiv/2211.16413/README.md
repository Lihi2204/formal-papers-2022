# Minimal Dynamical System for $\mathbb{R}^n$ (`arXiv:2211.16413v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Ankit Vishnubhotla's paper *"Minimal Dynamical System for $\mathbb{R}^n$"* (`arXiv:2211.16413v1`, `math.DS`, submitted November 29, 2022).

## Source & Attribution

- **Title**: *Minimal Dynamical System for $\mathbb{R}^n$*
- **Author(s)**: Ankit Vishnubhotla
- **Copyright**: Copyright © 2022 Ankit Vishnubhotla (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.16413 (`arXiv:2211.16413v1`, unversioned `arXiv:2211.16413`); arXiv math.DS (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Scope

- All compiled mathematical definitions, constructions, Lemma 1, Theorem 2, and Theorem 3 of `main.tex` are formalized faithfully on canonical `Mathlib` (`StoneCech`, `unitInterval`, `AddAction`, `ContinuousVAdd`) and `PaperLib` (`AddAction.StrongInclusion`, `AddAction.RegularUltrafilter`, `AddAction.IsAmbit`, `AddAction.AmbitHom`, `AddAction.AmbitEquiv`, `AddAction.IsUniversalAmbit`, `AddAction.UniversalAmbit`, `AddAction.IsUniversalMinimalFlow`, `AddAction.IsMinimal`, `AddAction.IsMinimalSet`) carriers under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.
- Section 1 (literature review) and Section 5 (informal open questions on $GL(n, \mathbb{R})$ and $SL(n, \mathbb{R})$) contain no formal claims and are out of formalization scope.

## Module Structure

- `Papers/arxiv-2211.16413.lean`: Umbrella module importing all components below.
- `Papers/arxiv-2211.16413/GridQuotient.lean`: Unit cube $\mathbb{I}^n$, integer shifts $h_N$ and Stone--Čech extensions on $\beta(\mathbb{Z}^n)$, boundary flips $\psi_A$, signed indicators $1'_C$, the compact Hausdorff quotient $(\beta(\mathbb{Z}^n) \times \mathbb{I}^n)/h$ (`AmbitQuotient`), exact fiber characterization, and the homeomorphism $(\mathbb{Z}^n \times \mathbb{I}^n)/h \simeq_{\mathrm{t}} \mathbb{R}^n$ (`gridQuotientHomeomorphRn`).
- `Papers/arxiv-2211.16413/CubeAction.lean`: Basepoint $[(0, 0)]_h$, translation homeomorphisms $\Lambda_1$ and $\Lambda_2$, the jointly continuous $\mathbb{R}^n$-action $\sigma$ (`instAddActionAmbitQuotient`, `instContinuousVAddAmbitQuotient`), and **Lemma 1** (`dense_orbit_ambitBase`, `ambitQuotient_isAmbit`).
- `Papers/arxiv-2211.16413/UniversalAmbitRn.lean`: Strong inclusion $F \Subset U$ (`StrongInclusion`), regular ultrafilters (`RegularUltrafilter`), uniform-separation closure disjointness (`disjoint_closure_rnToAmbitQuotient_of_uniform_separated`), and **Theorem 2** (`universalAmbitToQuotient`, `injective_universalAmbitToQuotient`, `universalAmbitRnEquiv`, `regularUltrafilterToQuotient`, `regularUltrafilterRnEquiv`, `ambitQuotient_isUniversalAmbit`).
- `Papers/arxiv-2211.16413/MinimalFlowRn.lean`: Universal $\mathbb{Z}^n$-ambit structure on $\beta(\mathbb{Z}^n)$ (`stoneCechZn_isUniversalAmbit`), intrinsic cube-boundary quotients $(M_{\mathbb{Z}^n} \times \mathbb{I}^n)/h$ (`FlowCubeQuotient`), closedness, $\mathbb{R}^n$-invariance, and minimality of $(M \times \mathbb{I}^n)/h \subseteq (\beta(\mathbb{Z}^n) \times \mathbb{I}^n)/h$ (`isMinimalSet_subAmbitSet`), and **Theorem 3** (`universalMinimalFlow_rn_homeomorph_flowCubeQuotient`, `exists_isUniversalMinimalFlow_rn_subAmbitSet`).
- `PaperLib/Dynamics/Minimal/RegularUltrafilter.lean`: Paper-independent construction of the compact Hausdorff universal ambit $S(G)$ of regular ultrafilters with respect to strong inclusion for any topological additive group $G$, and its canonical ambit equivalence with `AddAction.UniversalAmbit G`.
- `PaperLib/Dynamics/Minimal/UniversalAmbit.lean`: Paper-independent topological dynamics of $G$-ambits, universal ambits, and universal minimal flows for topological additive groups.

## Source Correspondence Table

| Paper Result (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2211_16413`) |
| :--- | :--- |
| Section 2 (`main.tex:50–70`): ambits, universal ambits, strong inclusion, regular ultrafilter universal ambit $S(G)$ | `AddAction.IsAmbit`, `AddAction.AmbitHom`, `AddAction.AmbitEquiv`, `AddAction.IsUniversalAmbit`, `AddAction.UniversalAmbit`, `AddAction.isUniversalAmbit_universalAmbit`, `StrongInclusion`, `RegularUltrafilter`, `RegularUltrafilter.principal`, `RegularUltrafilter.leftTranslate`, `RegularUltrafilter.toUniversalAmbit`, `AddAction.RegularUltrafilter.ambitEquivUniversalAmbit`, `AddAction.isUniversalAmbit_regularUltrafilter` |
| Section 3 (`main.tex:75–106`): $h_N$, $\psi_A$, $(\mathbb{Z}^n \times \mathbb{I}^n)/h \cong \mathbb{R}^n$, $(\beta(\mathbb{Z}^n) \times \mathbb{I}^n)/h$ | `intShift`, `stoneCechShift`, `cubeFlip`, `signedIndicator`, `ambitRel`, `AmbitQuotient`, `instT2SpaceAmbitQuotient`, `ambitQuotMk_eq_iff`, `gridRel`, `GridQuotient`, `gridQuotientHomeomorphRn` |
| Section 3 (`main.tex:107–119`): $\Lambda_1$, $\Lambda_2$, $\sigma$ | `lambdaOne`, `lambdaOneHomeomorph`, `lambdaTwo`, `lambdaTwoHomeomorph`, `sigmaMap`, `sigmaMap_eq_lambdaOne_comp_lambdaTwo`, `instAddActionAmbitQuotient`, `instContinuousVAddAmbitQuotient` |
| **Lemma 1** (`main.tex:120–156`) | `ambitBase`, `dense_orbit_ambitBase`, `ambitQuotient_isAmbit` |
| **Theorem 2** (`main.tex:158–202`) | `universalAmbitToQuotient`, `surjective_universalAmbitToQuotient`, `disjoint_closure_rnToAmbitQuotient_of_uniform_separated`, `injective_universalAmbitToQuotient`, `universalAmbitRnEquiv`, `regularUltrafilterToQuotient`, `regularUltrafilterRnEquiv`, `ambitQuotient_isUniversalAmbit` |
| **Theorem 3** (`main.tex:205–208`) | `stoneCechZn_isUniversalAmbit`, `exists_isMinimalSet_stoneCechZn`, `isUniversalMinimalFlow_subtype_stoneCechZn`, `FlowCubeQuotient`, `subAmbitSet`, `flowCubeQuotientSubtypeHomeomorph`, `isMinimalSet_subAmbitSet`, `universalMinimalFlow_rn_homeomorph_flowCubeQuotient`, `exists_isUniversalMinimalFlow_rn_subAmbitSet` |

## Verification

Verified under Lean `v4.36.0` via scoped `lake build`, `runLinter` (including axiom auditing), and `module-system` with zero `sorry`s and only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
