# Invariants from the Sweedler Power Maps on Integrals (`arXiv:2201.10710v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Invariants from the Sweedler power maps on integrals*
- **Author(s)**: Zhihua Wang, Gongxiang Liu, Libin Li
- **Copyright**: Copyright © 2022 Zhihua Wang, Gongxiang Liu, Libin Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.10710 (`arXiv:2201.10710v1`); DOI: https://doi.org/10.1016/j.jalgebra.2022.05.022; Journal of Algebra
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This repository formalizes the definitions, lemmas, propositions, theorems, corollaries, remarks, and concrete families of `main.tex` inside `namespace Papers.arxiv_2201_10710`, proved completely **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms. Including the prerequisite Tannakian twist-reconstruction results (`HopfAlgebra.exists_drinfeldTwist_bialgEquiv_natIso_of_monoidalEquiv` and `HopfAlgebra.isGaugeEquivalent_iff_exists_drinfeldTwist_bialgEquiv`, corresponding to Kashina–Montgomery–Ng Theorem 1.1 and Ng–Schauenburg Theorem 2.2), every theorem in the formalization is verified from first principles.

## Formalization Notes

Two positive-characteristic edge cases in `main.tex` (`arXiv:2201.10710v1`) are accompanied by compiling counterexamples and sharp repaired characterizations:

1. **Section 4 (`main.tex` line 532, `arXiv:2201.10710v1`) — Hopf order of $\mathbb{k} Q_8$ in characteristic $3$**:
   - Under the standing assumption of Section 4's $8$-dimensional semisimple comparison that $\mathrm{char}(\mathbb{k}) \neq 2$ (`main.tex` line 441), line 532 states that the idempotent left integral $\Lambda = \frac{1}{8}\sum_{g \in Q_8} g$ in $\mathbb{k} Q_8$ has Hopf order $4$.
   - Line 447 computes $P_2(\Lambda) = \frac{1}{4}\mathbbm{1} + \frac{3}{4}(-\mathbbm{1})$, while $P_0(\Lambda) = \mathbbm{1}$. When $\mathrm{char}(\mathbb{k}) = 3$ (which satisfies $\mathrm{char}(\mathbb{k}) \neq 2$), the coefficient $\frac{3}{4}$ vanishes, giving $P_2(\Lambda) = \mathbbm{1} = P_0(\Lambda)$ while $P_1(\Lambda) = \Lambda \neq \mathbbm{1}$, so $\Lambda$ has Hopf order $2$ rather than $4$ (the pairwise non-gauge-equivalence results for $\mathbb{k} Q_8$, $\mathbb{k} D_4$, and $K_8$, as well as the Hopf orders $4$ for $\mathbb{k} D_4$ and $8$ for $K_8$, hold in every characteristic $\neq 2$).
   - **Formalized counterexample and sharp repairs (`Papers/arxiv_2201_10710/SemisimpleEight.lean`)**:
     - Counterexample: `Papers.arxiv_2201_10710.hopfOrder_quatEight_zmodThree_counterexample` ($\mathbb{k} = \mathbb{F}_3$, satisfying $(2 : \mathbb{F}_3) \neq 0$, `IsIdempotentLeftIntegral`, `hopfOrder = 2`, and `hopfOrder ≠ 4`).
     - Sharp characterizations and downstream proofs: `Papers.arxiv_2201_10710.hopfOrder_quatEight_eq_four_iff` (`hopfOrder = 4 ↔ (3 : k) ≠ 0` whenever $(2 : k) \neq 0$), `Papers.arxiv_2201_10710.hopfOrder_quatEight_of_three_eq_zero`, `Papers.arxiv_2201_10710.hopfOrder_quatEight_of_charZero`, and `Papers.arxiv_2201_10710.semisimpleEight_pairwise_not_isGaugeEquivalent`.

2. **Section 5, Example 5.6 (`main.tex` lines 707–710, `arXiv:2201.10710v1`) — Dihedral Killing radicals in positive characteristic**:
   - For the dihedral group $D_n = \{1, a, \dots, a^{n-1}, b, ba, \dots, ba^{n-1}\}$ ($a^n = 1$, $b^2 = 1$, $aba = b$) over a field $\mathbb{k}$ with $2n \neq 0$ in $\mathbb{k}$, Example 5.6 states that $(\mathbb{k} D_n)^\perp = 0$ when $n$ is odd, and that $(\mathbb{k} D_n)^\perp = \langle 1 - a^{n/2} \rangle$ (with quotient Hopf algebra $\simeq_{\mathrm{bialg}} \mathbb{k} D_{n/2}$) when $n$ is even.
   - Restricting the Killing form of $\mathbb{k} D_n$ to $\mathrm{span}_{\mathbb{k}}\{R, S\}$, where $R = \sum_{i=0}^{n-1} a^i$ and $S = \sum_{i=0}^{n-1} b a^i$, gives eigenvectors $R + S$ and $R - S$ with eigenvalues $n(n + 3)$ and $n(n - 1)$ for odd $n$, and $4m(m + 3)$ and $4m(m - 1)$ for even $n = 2m$. When the corresponding eigenvalue vanishes in $\mathbb{k}$ (compatible with $2n \neq 0$), $R - S$ or $R + S$ is a nonzero element of $(\mathbb{k} D_n)^\perp$ outside $\langle 1 - a^{n/2} \rangle$.
   - **Formalized counterexamples and sharp repairs (`Papers/arxiv_2201_10710/DihedralKillingRadical.lean`)**:
     - Counterexamples: `Papers.arxiv_2201_10710.killingRadical_dihedralSeven_zmodThree_ne_bot` ($n = 7$, $\mathbb{k} = \mathbb{F}_3$, where $2 \cdot 7 \equiv 2 \neq 0$ and $n - 1 \equiv 0 \pmod{3}$) and `Papers.arxiv_2201_10710.evenDihedralFour_zmodFive_counterexample` ($n = 4$, $\mathbb{k} = \mathbb{F}_5$, where $2 \cdot 4 \equiv 3 \neq 0$ and $m + 3 \equiv 0 \pmod{5}$).
     - Sharp characterizations and downstream quotient isomorphism: `Papers.arxiv_2201_10710.killingRadical_dihedral_odd_eq_bot_iff` (`(killingRadical k (MonoidAlgebra k (DihedralGroup n))) = ⊥ ↔ (n : k) - 1 ≠ 0 ∧ (n : k) + 3 ≠ 0`), `Papers.arxiv_2201_10710.killingRadical_dihedral_even_eq_ideal_iff` (`(killingRadical k (MonoidAlgebra k (DihedralGroup (2 * m)))) = evenDihedralIdeal k m ↔ (m : k) - 1 ≠ 0 ∧ (m : k) + 3 ≠ 0`), `Papers.arxiv_2201_10710.instIsHopfIdealEvenDihedralIdeal`, `Papers.arxiv_2201_10710.finrank_evenDihedralIdeal`, `Papers.arxiv_2201_10710.evenDihedralQuotientBialgEquiv`, `Papers.arxiv_2201_10710.killingRadical_dihedral_odd_eq_bot_of_charZero`, and `Papers.arxiv_2201_10710.killingRadical_dihedral_even_of_charZero`.

## Paper Section-to-Module Map (`Papers/arxiv_2201_10710/`)

| Paper Section / Result | Module | Key Declarations (`Papers.arxiv_2201_10710`) |
| :--- | :--- | :--- |
| Sec. 2–3: $P_n$, Prop. 3.1, Rem. 3.2 | `SweedlerPower.lean` | `sweedlerPower`, `mul_sweedlerPower_leftIntegral`, `sweedlerPower_leftIntegral_mem_center`, `daggerIter`, `daggerDescProd`, `list_prod_mul_sweedlerPower_pow` |
| Sec. 3: $R, T$, Lemma 3.3, Thm. 3.4, Rem. 3.5 | `TwistedSweedlerPower.lean` | `twistR`, `twistT`, `twistedCoprod_iterComulMul_leftIntegral`, `twistedCoprodRev_iterComulMulRev_leftIntegral`, `sweedlerPower_drinfeldTwistDeform_eq_twistT_mul`, `sweedlerPower_drinfeldTwistDeform_eq_qInvElem_mul`, `sweedlerPower_drinfeldTwistDeform_eq_of_isUnimodular` |
| Sec. 4: Eqs. (4.1)–(4.2), Thm. 4.1, Props. 4.2–4.4 | `GaugeInvariants.lean` | `exists_twist_bialgEquiv_scalar_sweedlerPower_of_monoidalEquiv`, `mvOrderedEval`, `mvOrderedEval_sweedlerPower_eq_zero_iff_of_isGaugeEquivalent`, `exists_leftIntegral_aeval_sweedlerPowerCenter_eq_zero_of_isGaugeEquivalent`, `aeval_sweedlerPowerCenter_eq_zero_iff_of_isGaugeEquivalent`, `character_sweedlerPower_div_eq_of_monoidalEquiv`, `character_sweedlerPower_idempotent_eq_of_monoidalEquiv` |
| Sec. 4: Prop. 4.5 (Chevalley), Hopf order gauge invariance, Sec. 5 gauge-invariance corollaries | `ChevalleyAndHopfOrder.lean` | `character_sweedlerPower_eq_zero_of_chevalley`, `hopfOrder`, `hopfOrder_eq_of_isGaugeEquivalent`, `nthIndicator_eq_of_isGaugeEquivalent` (Thm. 5.3), `finrank_killingRadical_eq_of_isGaugeEquivalent` (Cor. 5.5), `sweedlerFour_chevalley_and_hopfOrder_witness` |
| Sec. 4: $12$-dim pointed Hopf algebras $\mathcal{A}_0, \mathcal{A}_1, \mathcal{B}_0, \mathcal{B}_1$ | `PointedTwelveAlgebras.lean` | `PointedTwelve`, `PointedA0`, `PointedA1`, `PointedB0`, `PointedB1`, `PointedTwelve.leftInt`, `PointedTwelve.antipode_sq_leftInt`, `PointedTwelve.trace_antipode`, `isEmpty_pointedA0_algEquiv_pointedA1`, `pointedA0AlgEquiv`, `pointedA1AlgEquiv` |
| Sec. 4: Indicators, Table 1, mutual gauge inequivalence of $\mathcal{A}_0, \mathcal{A}_1, \mathcal{B}_0, \mathcal{B}_1$ | `PointedTwelveInvariants.lean` | `PointedTwelve.nthIndicator_neg_one`, `PointedTwelve.nthIndicator_two`, `pointedA0_table1_col1`..`pointedB1_table1_col1`, `pointedA0_sweedlerPower_repr_eq_pointedA1`, `pointedTwelve_pairwise_not_isGaugeEquivalent`, `exists_primSixthRoot_and_pointedTwelve_pairwise_not_isGaugeEquivalent` |
| Sec. 4: $8$-dim semisimple Kac algebra $K_8$ | `KacEightAlgebra.lean` | `KacEight`, `KacEight.finrank_eq`, `KacEight.idempotentIntegral`, `KacEight.instIsSemisimpleRing`, `KacEight.instIsUnimodular` |
| Sec. 4: $\mathbb{k} Q_8$, $\mathbb{k} D_4$, $K_8$, Table 2, Hopf orders $4, 4, 8$ | `SemisimpleEight.lean` | `quatEightIntegral`, `dihedralFourIntegral`, `kacEight_sweedlerPower_two`..`eight`, `semisimpleEight_pairwise_not_isGaugeEquivalent`, `hopfOrder_quatEight_eq_four_iff`, `hopfOrder_dihedralFour`, `hopfOrder_kacEight` |
| Sec. 5: Thm. 5.1, Rem. 5.2, (5.1), Thm. 5.3, $\mathrm{tr}(S^{\pm 1, \pm 2})$, Prop. 5.4 | `TwistedCointegrals.lean` | `twistedRightCointegral`, `isRightCointegral_twistedRightCointegral`, `nthIndicator`, `nthIndicator_eq_rightCointegral_antipode_sweedlerPower`, `nthIndicator_drinfeldTwistDeform`, `trace_invAntipode_drinfeldTwistDeform`, `killingForm_drinfeldTwistDeform`, `killingRadicalDrinfeldTwistEquiv` |
| Sec. 5: Example 5.6 ($\mathbb{k} D_n$ Killing radical) | `DihedralKillingRadical.lean` | `killingRadical_dihedralSeven_zmodThree_ne_bot`, `evenDihedralFour_zmodFive_counterexample`, `killingRadical_dihedral_odd_eq_bot_iff`, `killingRadical_dihedral_even_eq_ideal_iff`, `evenDihedralQuotientBialgEquiv` |
| Sec. 5: Example 5.7 ($H_{n,d}$ generalized Taft algebra) | `GeneralizedTaftAlgebra.lean` | `GenTaft`, `GenTaft.finrank_eq`, `GenTaft.killingRadical_eq_span`, `GenTaft.finrank_killingRadical`, `genTaft_four_two_rat_witness` |

## Supporting Hopf Algebra Foundations (`PaperLib/Algebra/HopfAlgebra/`)

Paper-independent, universe-polymorphic Hopf algebra infrastructure shared across the repository:
- `DrinfeldTwist.lean`: `HopfAlgebra.TwistCocycle`, invertible elements $Q_J$ and $Q_J^{-1}$, and all five AEGN cocycle identities.
- `TwistedHopfAlgebra.lean`: `HopfAlgebra.TwistDeform J` ($H^J$), bialgebra/Hopf structures, trivial and inverse twist equivalences, integral and modular-character transport, and the Klein four-group witness.
- `Radford.lean`: `invAntipode`, `modularShiftLeft`/`modularShiftRight`, `modularDagger`, Larson–Radford and Kashina–Montgomery–Ng integral coproduct identities, and Radford's trace and strong-invariance identities.
- `KillingForm.lean`: `adjointRep`, `killingForm`, `killingRadical`, isomorphism transport, and the group-algebra centralizer formula.
- `ModuleCategory.lean`: `Bialgebra.FDModCat` monoidal $R$-linear category, characters, regular representation tensor isomorphisms, and finite-length Krull–Schmidt power cancellation.
- `TwistedModuleEquiv.lean`: automatic additivity for full faithful functors, three-fold tensor pentagon/unitor identities, and the strong monoidal equivalence `TwistCocycle.fdModCatEquiv`.
- `GaugeEquivalence.lean`: `HopfAlgebra.IsGaugeEquivalent`, dimension and regular-object transport, Tannakian twist reconstruction (`exists_drinfeldTwist_bialgEquiv_natIso_of_monoidalEquiv`), and `isGaugeEquivalent_iff_exists_drinfeldTwist_bialgEquiv`.
