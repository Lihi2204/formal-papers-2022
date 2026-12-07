# A New Approach to Projectivity in the Categories of Complexes, II

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A new approach to projectivity in the categories of complexes, II*
- **Author(s)**: Driss Bennis, Juan Ramón García Rozas, Hanane Ouberka, Luis Oyonarte
- **Copyright**: Copyright © 2022 Driss Bennis, Juan Ramón García Rozas, Hanane Ouberka, Luis Oyonarte (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.01067 (`arXiv:2203.01067v1`); arXiv math.CT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint `arXiv:2203.01067v1`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory provides a complete, unconditional formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of all definitions, lemmas, propositions, theorems, corollaries, and counterexamples in `arXiv:2203.01067v1` (Sections 1–3). No external megatheorem axioms or open-conjecture hypotheses are assumed.

Every result is formalized over an arbitrary associative ring with unit `R` (`[Ring R]`, without commutativity or finiteness assumptions unless explicitly stated in the paper) on the canonical categories `ModuleCat.{u} R` of left $R$-modules, `ChainComplex (ModuleCat.{u} R) ℤ` of chain complexes, and `HomotopyCategory (ModuleCat.{u} R) (ComplexShape.down ℤ)` of chain complexes modulo chain homotopy. All paper-specific declarations reside in `namespace Papers.arxiv_2203_01067` and are re-exported by the umbrella module `Papers/arxiv_2203_01067.lean`.

Cited background theorems invoked in the paper's proofs are proved under standard Lean axioms, including:
- Categorical finite presentability (`IsFinitelyPresentable.{u}`) in `ChainComplex (ModuleCat.{u} R) ℤ` coinciding with bounded chain complexes of finitely presented $R$-modules (García Rozas, *Covers and Envelopes in the Category of Complexes of Modules*, Lemma 4.1.1).
- Faith's (1966) theorem characterizing quasi-Frobenius rings over an arbitrary associative ring `R` as rings over which every projective left $R$-module is injective (`isQuasiFrobenius_iff_forall_projective_injective_moduleCat`).
- Identification of the subprojectivity domain of Gorenstein-projective objects with their right $\mathrm{Ext}^1$-orthogonal in any abelian category with enough projectives (`subprojDom_isGorensteinProjective`, Amzil–Bennis–García Rozas–Ouberka–Oyonarte 2021, Corollary 2.28), and the Yang–Liu (2011, Theorem 2.2) theorem identifying Gorenstein-projective chain complexes with complexes of Gorenstein-projective $R$-modules (`isGorensteinProjective_chainComplex_eq_termwiseClass`).

## Section-to-Module Mapping

| Source section & items (`arXiv:2203.01067v1`) | Lean module | Key declarations (`Papers.arxiv_2203_01067`) |
|:--- |:--- |:--- |
| Section 1 (Introduction, lines 123–173): subprojectivity in abelian categories, sphere/disk/shifted complexes, boundedness, complex classes $\#\mathcal{L}$, $\mathscr{C}^b(\mathcal{L})$, $\mathscr{C}^-(\mathcal{L})$, $\widetilde{\mathcal{L}}$, projective complexes, homotopy criteria | `Papers/arxiv_2203_01067/Foundations.lean` | `IsSubprojective`, `FactorsThroughProjective`, `subprojDomObj`, `subprojDom`, `sphereComplex`, `diskComplex`, `chainShift`, `IsBoundedAbove`, `IsBoundedBelow`, `IsBounded`, `termwiseClass`, `boundedTermwiseClass`, `boundedBelowTermwiseClass`, `exactCyclesClass`, `instEnoughProjectivesChainComplex`, `isProjective_chainComplex_eq_exactCyclesClass`, `isSubprojective_chainComplex_iff_subsingleton_homotopyCategory`, `acyclic_iff_forall_isSubprojective_sphereComplex_self` |
| Section 1 (lines 126, 134), Section 2 (Lemma 2.1 , Lemma 2.5 ), Section 3 (lines 370–376: $\mathrm{Hom}^\bullet(X, Y)$ and Definition 3.4 $dg\widetilde{\mathcal{L}}$) | `Papers/arxiv_2203_01067/HomAndFlat.lean` | `IsCovariantHomExact`, `IsContravariantHomExact`, `homBullet`, `homBulletCyclesEquivHomShiftLeft`, `homBulletHomologyEquivHomotopyHomShiftLeft`, `homBulletFunctor`, `instPreservesFiniteLimitsHomBulletFunctor`, `dgClass`, `FactorsThroughClass`, `exists_homotopy_factorsThroughClass_of_isBoundedAbove`, `exists_homotopy_factorsThroughClass_of_isBoundedBelow`, `flatModules`, `fpModules`, `subprojDom_fpModules`, `flatComplexes` |
| Section 1 (lines 142, 154: $\mathcal{FP}_{\mathscr{C}(R)} = \mathscr{C}^b(\mathcal{FP}_{R\text{-Mod}})$) | `Papers/arxiv_2203_01067/CompactComplexes.lean` | `isFinitelyPresentable_moduleCat_iff`, `isFinitelyPresentable_chainComplex_iff`, `fpComplexes`, `fpComplexes_eq_boundedTermwiseClass` |
| Section 2 (lines 190–312): Proposition 2.2, Lemma 2.3, Proposition 2.4, Theorem 2.6, two unnumbered corollaries (lines 272–277), Example 2.9, Example 2.10 | `Papers/arxiv_2203_01067/ParticularComplexes.lean` | `isQuasiFrobenius_iff_forall_projective_injective_moduleCat`, `subprojective_of_cycles_tfae`, `mem_subprojDomObj_chainShift_diskComplex_iff`, `mem_subprojDomObj_sigma_chainShift_diskComplex_iff`, `mem_subprojDomObj_of_acyclic_of_isBoundedBelow`, `flatComplexes_le_subprojDomObj_of_boundedBelow_fp`, `acyclic_le_subprojDomObj_of_boundedBelow_projective`, `exists_not_isBounded_and_acyclic_not_mem_subprojDomObj`, `IsLeftIFRing`, `exists_boundedBelow_fp_and_acyclic_mem_subprojDomObj_not_cycles` |
| Section 3 (, lines 328–442): Theorem 3.1, Theorem 3.2, Proposition 3.3, Lemma 3.5, Theorem 3.6, Corollaries 3.7–3.9 | `Papers/arxiv_2203_01067/ComplexClasses.lean` | `subprojDom_exactCyclesClass_eq_termwiseClass_iff`, `subprojDom_termwiseClass_eq_exactCyclesClass_iff`, `subprojDom_isGorensteinProjective`, `isGorensteinProjective_chainComplex_eq_termwiseClass`, `gorensteinProjective_extRightOrthogonal_eq_exactCyclesClass_iff`, `dgClass_isProjective_iff`, `boundedBelowTermwiseClass_le_dgClass`, `subprojDom_complexClasses_tfae`, `flat_complex_tfae`, `acyclic_complex_tfae`, `projective_complex_tfae` |
| Umbrella re-export | `Papers/arxiv_2203_01067.lean` | Re-exports all five modules above |

## Concrete Non-Vacuity Witnesses

In addition to general theorems over arbitrary associative rings `[Ring R]`, the formalization instantiates its non-semisimple quasi-Frobenius, non-regular left IF, and Gorenstein-projective hypotheses on the ring `ZMod 4`:
- `exists_not_isBounded_and_acyclic_not_mem_subprojDomObj_zmod_four` (`ParticularComplexes.lean`): exhibits an unbounded complete resolution `P` and an exact complex `E` over `ZMod 4` satisfying cyclewise subprojectivity `∀ n, subprojDomObj (P.X n) (E.cycles n)` while failing `subprojDomObj P E`.
- `exists_boundedBelow_fp_and_acyclic_mem_subprojDomObj_zmod_four` (`ParticularComplexes.lean`): exhibits a bounded disk complex `D` of finitely presented `ZMod 4`-modules and an exact complex `N` with `subprojDomObj D N` whose degree-`1` cycle fails `subprojDomObj (D.X 1) (N.cycles 1)`.
- `isGorensteinProjective_sphereComplex_zmod4IdealTwo`, `mem_dgClass_sphereComplex_zmod4IdealTwo`, and `not_projective_sphereComplex_zmod4IdealTwo` (`ComplexClasses.lean`): verifies that the principal ideal `(2)` in `ZMod 4` gives a Gorenstein-projective chain complex in `dgClass (isGorensteinProjective _)` that is not projective.
