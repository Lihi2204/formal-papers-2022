# Formalization of arXiv:2207.08684v4 — *Pre-measure spaces and pre-integration spaces in predicative Bishop-Cheng measure theory*

- **Paper**: Iosif Petrakis and Max Zeuner, *Pre-measure spaces and pre-integration spaces in predicative Bishop-Cheng measure theory* ([arXiv:2207.08684v4](https://arxiv.org/abs/2207.08684), *Logical Methods in Computer Science* 20:4, 2024)
- **Source**: `PetrakisZeuner.tex` (`arXiv:2207.08684v4`, LMCS 20:4, 2024)
- **Root umbrella**: `Papers/arxiv_2207_08684.lean` (`Papers.arxiv_2207_08684`)
- **Namespace**: `Papers.arxiv_2207_08684.BishopMeasure`
- **Verification**: `0` errors, `0` warnings, `0` `sorry`s, standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Pre-measure spaces and pre-integration spaces in predicative Bishop-Cheng measure theory*
- **Author(s)**: Iosif Petrakis, Max Zeuner
- **Copyright**: Copyright © 2022 Iosif Petrakis, Max Zeuner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.08684 (`arXiv:2207.08684v4`); DOI: https://doi.org/10.46298/lmcs-20(4:2)2024; Logical Methods in Computer Science, Volume 20, Issue 4 (October 7, 2024) lmcs:9808
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Highlights

1. **Bishop Set Theory Foundations & Complemented Subsets (`BishopSubset.lean`, `ComplementedSubset.lean`, `SubsetFamily.lean`, `ComplementedFamily.lean`)**:
   - Models Bishop sets with inequality (`Setoid X` + `Inequality X`), discreteness (`IsDiscrete`), tightness (`IsTight`), setoid homomorphisms (`SetoidHom`), universe-polymorphic Bishop subsets (`BishopSubset.{u, v} X`) with injective setoid embeddings `Carrier → X`, partial functions (`PartialFun`), and strongly extensional partial functions (`StronglyExtPartialFun`).
   - Formalizes complemented subsets (`ComplementedSubset`) with positive disjointness (`Apart`), the Bishop-Cheng linear operations (`cOr`, `cAnd`, `cNeg`, `cDiff`), distributive lattice and De Morgan laws (Proposition 3.7), non-absorption witnesses (`not_absorption_and_or`, `not_absorption_or_and`), detachable subsets (Example 3.4), and the inverse correspondence between complemented subsets and strongly extensional Boolean partial functions (`charFun`, `delta`, Propositions 3.8 and 3.9).
   - Formalizes set-indexed families and sets of subsets (`SubsetFamily`, `IsSubsetSet`, `reindexedSet`), interior unions (`interiorUnion`, `sigmaSubset`, Remark 4.6), interior intersections (`interiorInter`, Remark 4.10), families and sets of partial functions (`PartialFunFamily`, `IsPartialFunSet`), and families and sets of complemented subsets (`ComplementedFamily`, `IsComplementedSet`).
2. **Pre-Measure Spaces & Dirac Pre-Measures (`PreMeasure.lean`, `DiracPreMeasure.lean`)**:
   - Formalizes `PreMeasureSpaceStar` (using the set-quantified difference law `(PMS_2^*)`) and `PreMeasureSpace` (using the `Fam(1, B X)`-quantified law `(PMS_2)`), proving `PreMeasureSpace.toStar`, distributive lattice laws, non-absorption (`not_preMeasure_absorption`), compiling disproofs of both directions of Corollary 6.4(ii), and exact domain-aware order characterizations (`indexLE_iff_pos_le_and_neg_le_dom`, `indexLE_iff_complSubset_le_of_dom_equiv`, `indexLE_iff_complSubset_le_of_isTotal`).
   - Formalizes the total Dirac pre-measure on complemented detachable subsets (`diracTotalPreMeasure`, Proposition 6.5) and the repaired partial Dirac pre-measure (`diracPartialPreMeasure`, Proposition 6.7), paired with compiling counterexamples (`dirac2_counterexample_not_isSet`, `dirac2_counterexample_not_pms3`) for the two hypotheses omitted in the source.
3. **Real Partial Functions, Pre-Integration Spaces & Locally Compact Metric Spaces (`PreIntegration.lean`, `LocallyCompactMetric.lean`)**:
   - Formalizes real-valued partial function operations (`pAbs`, `pSmul`, `pAdd`, `pMul`, `pMin`, `pMax`, `pConst`, `pMinConst`, `pSub`), `ℕ+`-subsequences (`subseq`), infinite series of partial functions and strong extensionality (`sigmaPartialFun`, `sigmaPartialFun_isStronglyExtensional`, Proposition 7.4), and `PreIntegrationSpace` (Definition 8.2, with repaired non-negative `(PIS_5)` alongside `UnrepairedPIS5`).
   - Formalizes locally compact metric spaces with a modulus of local compactness (`LocallyCompactModulusSpace`), compactly supported functions uniformly continuous on bounded sets (`SuppFun`), Theorem 8.3 (`lcmsPreIntegrationSpace`), and the counterexample `lcms_unrepaired_pis5_false` refuting `UnrepairedPIS5`.
4. **Simple Functions over a Pre-Measure Space (`SimpleCore.lean`, `SimpleDisjoint.lean`, `SimpleApprox.lean`, `SimpleFunction.lean`)**:
   - Formalizes `SimpleFun`, `simpleDom`, `simplePartialFun`, `simpleSet` (Section 9, simple functions), Lemma 9.2 under `(PMS_2^*)`, the disjoint representation `disjrep` (Lemma 9.4), disjoint simple-function induction (`simple_induction`), monotonicity and congruence of the simple integral (Lemma 9.6), the countable-choice-free approximation map `simpleApproxIdx` (Lemma 9.7), and the positive-measure lower-bound lemma (`exists_pos_subset_of_le_const`, Lemma 9.8).
   - Proves Theorem 9.9 (`simplePreIntegrationSpaceStar` and `simplePreIntegrationSpace`) without countable choice, alongside the counterexample `simple_unrepaired_pis5_false`.
5. **Canonically Integrable Functions & Banach $L^1$-Completion (`CanonicalCore.lean`, `CanonicalOps.lean`, `CanonicalAbsCut.lean`, `CanonicallyIntegrable.lean`, `PreIntNorm.lean`, `L1Completion.lean`)**:
   - Formalizes Lemma 10.1, canonical representations `CanonRep L`, canonical domains `canonDom`, canonically integrable partial functions `canonPartialFun`, the canonical embedding `canonEmbed` (Definition 10.2), the 3-term block operations (`canonAdd`, `canonSmul`, `canonAbs`, `canonCutOne`), and Lemma 10.3 including the constructive compression `canonPsi`.
   - Proves the predicative Lebesgue's series theorem (`lebesgue_series_exists`, `lebesgue_series_tendsto`, Theorem 10.4), finite-sum approximation (`canon_finSum_approx_tendsto`, Corollary 10.5), and Theorem 10.6 (`canonPreIntegrationSpace`), alongside `canon_unrepaired_pis5_false`.
   - Equips `L1Quotient L := Quotient (l1Setoid L)` with canonical Mathlib `NormedAddCommGroup` and `NormedSpace ℝ` instances and continuous linear integral `l1IntegralCLM` (Proposition 10.7), proves isometric embedding, density, and completeness (`canonEmbedL1LI`, `denseRange_canonEmbedL1LI`, `canon_complete_of_cauchy_modulus`, `instCompleteSpaceL1QuotientCanon`, Theorem 10.8), and instantiates nontrivial intended-domain Banach spaces on `ℝ` with Lebesgue measure (`realLebesguePreIntegrationSpace`) and on `ℕ` across the full `PreMeasureSpace → simplePreIntegrationSpace → canonPreIntegrationSpace → L1Quotient` pipeline (`diracNatPreIntegrationSpace`).

## Source-to-Lean Correspondence

All declarations live in `Papers.arxiv_2207_08684.BishopMeasure`:

| Paper Item (`PetrakisZeuner.tex`) | Lean Module(s) | Key Declarations |
| :--- | :--- | :--- |
| Sec. 3, Defs. 3.1, 3.2, 3.3, Ex. 3.4, Rem. 3.5, Def. 3.6, Props. 3.7, 3.8, 3.9 | `BishopSubset.lean`, `ComplementedSubset.lean` | `Inequality`, `BishopSubset`, `SubsetEmbedding`, `PartialFun`, `StronglyExtPartialFun`, `pOr`, `pAnd`, `pNot`, `pDiff`, `ComplementedSubset`, `detachableInequality`, `detachableSubset`, `charFun`, `delta`, `cOr`, `cAnd`, `cNeg`, `cDiff`, `not_absorption_and_or`, `not_absorption_or_and`, `delta_charFun`, `charFun_delta`, `charFun_cOr`, `charFun_cAnd`, `charFun_cDiff`, `delta_seOr`, `delta_seAnd`, `delta_seDiff` |
| Sec. 4, Defs. 4.1, 4.2, Ex. 4.3, Defs. 4.4, 4.5, Rems. 4.6, 4.7, 4.8, Def. 4.9, Rems. 4.10, 4.11, 4.12 | `SubsetFamily.lean` | `DepOpEquiv`, `depOpSetoid`, `SubsetFamily`, `detachablePosFamily`, `detachableNegFamily`, `SubsetFamily.IsSubsetSet`, `SubsetFamily.reindexedSet`, `SubsetFamily.interiorUnion`, `SubsetFamily.sigmaSubset`, `SubsetFamily.interiorUnion_embedding_of_pairwiseDisjoint`, `SubsetFamily.interiorUnion_constFamily`, `SubsetFamily.interiorUnion_pairFamily`, `SubsetFamily.interiorInter`, `SubsetFamily.interiorInter_equiv_iff_depOpEquiv`, `SubsetFamily.interiorInter_isPiSection`, `SubsetFamily.interiorInter_isDiscrete`, `SubsetFamily.interiorInter_constFamily`, `SubsetFamily.interiorInter_pairFamily` |
| Sec. 5, Defs. 5.1, 5.2, 5.3 | `ComplementedFamily.lean` | `PartialFunFamily`, `PartialFunFamily.IsStronglyExtensional`, `PartialFunFamily.IsPartialFunSet`, `PartialFunFamily.reindexedSet`, `ComplementedFamily`, `ComplementedFamily.IsComplementedSet`, `ComplementedFamily.reindexedSet`, `detachableComplementedFamily`, `ComplementedFamily.charFunFamily` |
| Sec. 6, Pre-measure spaces, Cor. 6.4, Props. 6.5, 6.7 | `PreMeasure.lean`, `DiracPreMeasure.lean` | `PreMeasureSpaceStar`, `PreMeasureSpace`, `PreMeasureSpace.toStar`, `PreMeasureSpaceStar.indexLE`, `not_preMeasure_absorption`, `fin4_partialPreMeasure_exists`, `not_indexLE_imp_complSubsetLE`, `not_complSubsetLE_imp_indexLE`, `PreMeasureSpaceStar.indexLE_iff_pos_le_and_neg_le_dom`, `PreMeasureSpaceStar.indexLE_iff_complSubset_le_of_dom_equiv`, `PreMeasureSpaceStar.indexLE_iff_complSubset_le_of_isTotal`, `diracTotalPreMeasure`, `deltaComplFamily`, `diracPartialPreMeasure`, `diracPartialPreMeasure_nontrivial_partial`, `dirac2_counterexample_not_isSet`, `dirac2_counterexample_not_pms3` |
| Sec. 7, Real-valued partial functions, subsequences, series of partial functions, Prop. 7.4 | `PreIntegration.lean` | `realInequality`, `pAbs`, `pSmul`, `pAdd`, `pMul`, `pMin`, `pMax`, `pConst`, `pMinConst`, `pSub`, `SubsetFamily.subseq`, `PartialFunFamily.subseq`, `sigmaDomain`, `sigmaPartialFun`, `sigmaPartialFun_isStronglyExtensional` |
| Sec. 8, Def. 8.2, Thm. 8.3 | `PreIntegration.lean`, `LocallyCompactMetric.lean` | `PreIntegrationSpace`, `PreIntegrationSpace.UnrepairedPIS5`, `metricInequality`, `LocallyCompactModulusSpace`, `SuppFun`, `lcmsPreIntegrationSpace`, `lcms_unrepaired_pis5_false` |
| Sec. 9, Simple functions, Lemmas 9.2, 9.4, simple-function induction, Lemmas 9.6, 9.7, 9.8, Thm. 9.9 | `SimpleCore.lean`, `SimpleDisjoint.lean`, `SimpleApprox.lean`, `SimpleFunction.lean` | `charReal`, `SimpleFun`, `simpleDom`, `simplePartialFun`, `simpleSet`, `simpleRawIntegral`, `PreMeasureSpaceStar.pre10_2_i`–`pre10_2_iv`, `IsDisjointSimple`, `disjrep`, `disjrep_isDisjointSimple`, `disjrep_equiv`, `disjrep_integral`, `simple_induction`, `simpleRawIntegral_le_of_le`, `simpleRawIntegral_congr`, `simpleApproxIdx`, `exists_pos_subset_of_le_const`, `simpleAbsOp`, `simpleCutOneOp`, `simplePreIntegrationSpaceStar`, `simplePreIntegrationSpace`, `simple_unrepaired_pis5_false` |
| Sec. 10, Lemma 10.1, Def. 10.2, Lemma 10.3, Thm. 10.4, Cor. 10.5, Thm. 10.6, Prop. 10.7, Thm. 10.8 | `CanonicalCore.lean`, `CanonicalOps.lean`, `CanonicalAbsCut.lean`, `CanonicallyIntegrable.lean`, `PreIntNorm.lean`, `L1Completion.lean` | `integral_nonneg_of_isNonneg`, `integral_le_of_le`, `abs_integral_le_integral_abs`, `exists_pos_hasSum_of_integral_add_pos`, `CanonRep`, `canonDom`, `canonPartialFun`, `canonPartialFunFamily`, `canonEmbed`, `canonIntegral`, `canonAdd`, `canonSmul`, `canonAbs`, `canonCutOne`, `abs_canonIntegral_le_canonIntegral_abs`, `canonIntegral_nonneg_of_isNonneg`, `canonIntegral_le_of_le`, `canonIntegral_congr`, `canonPsi`, `IsFullSubset`, `lebSeriesDom`, `lebesgue_series_exists`, `lebesgue_series_tendsto`, `canon_finSum_approx_tendsto`, `canonPreIntegrationSpace`, `canon_unrepaired_pis5_false`, `l1Rel`, `l1NormRaw`, `L1Quotient`, `l1IntegralCLM`, `preIntNorm_vecSpace_and_norm`, `l1NormRaw_canonEmbed`, `canonEmbedL1LI`, `denseRange_canonEmbedL1LI`, `canon_complete_of_cauchy_modulus`, `instCompleteSpaceL1QuotientCanon`, `realLebesguePreIntegrationSpace`, `diracNatPreIntegrationSpace` |

## Formalization Notes

During formalization of `PetrakisZeuner.tex` (`arXiv:2207.08684v4`), four minor repairs to compiled statements were identified, verified via compiling standard-Lean-axioms counterexamples under all remaining hypotheses, and resolved with sharp repaired theorems covering all downstream results:

1. **Order characterization on partial complemented subsets (Section 6, Corollary 6.4(ii), `PetrakisZeuner.tex`, `arXiv:2207.08684v4`)**:
   With index order $i \le j :\Leftrightarrow i \wedge j =_I i$ (Section 6, definition of a pre-measure space) and complemented-subset inclusion $\boldsymbol{A} \subseteq \boldsymbol{B} :\Leftrightarrow A^1 \subseteq B^1 \land B^0 \subseteq A^0$ (Definition 3.3), the Bishop-Cheng conjunction has domain $\mathrm{dom}(\boldsymbol{A}) \cap \mathrm{dom}(\boldsymbol{B})$, so $i \wedge j =_I i$ holds iff $\lambda_0^1(i) \subseteq \lambda_0^1(j)$ and $\lambda_0^0(i) \subseteq \mathrm{dom}(\boldsymbol{\lambda}_0(j))$, whereas $\boldsymbol{\lambda}_0(i) \subseteq \boldsymbol{\lambda}_0(j)$ reverses the inclusion on negative parts. Both implications fail on the 4-element partial complemented pre-measure space over `Fin 2` ($(\{0\}, \emptyset), (\{0\}, \{1\}), (\emptyset, \{0\}), (\emptyset, \{0,1\})$ with Dirac mass at `0`).
   - **Disproofs & non-vacuity witness** (`PreMeasure.lean`): `Papers.arxiv_2207_08684.BishopMeasure.not_indexLE_imp_complSubsetLE`, `Papers.arxiv_2207_08684.BishopMeasure.not_complSubsetLE_imp_indexLE`, `Papers.arxiv_2207_08684.BishopMeasure.fin4_partialPreMeasure_exists`.
   - **Sharp repairs** (`PreMeasure.lean`): `Papers.arxiv_2207_08684.BishopMeasure.PreMeasureSpaceStar.indexLE_iff_pos_le_and_neg_le_dom`, `Papers.arxiv_2207_08684.BishopMeasure.PreMeasureSpaceStar.indexLE_iff_complSubset_le_of_dom_equiv`, `Papers.arxiv_2207_08684.BishopMeasure.PreMeasureSpaceStar.indexLE_iff_complSubset_le_of_isTotal` (the two relations coincide whenever $\mathrm{dom}(\boldsymbol{\lambda}_0(i)) = \mathrm{dom}(\boldsymbol{\lambda}_0(j))$, in particular for total subsets).

2. **Two omitted hypotheses in the partial Dirac pre-measure construction (Section 6, Proposition 6.7, `PetrakisZeuner.tex`, `arXiv:2207.08684v4`)**:
   The definition of a pre-measure space (Section 6) requires the complemented family to be a *set* ($\boldsymbol{\lambda}_0(i) = \boldsymbol{\lambda}_0(j) \Rightarrow i =_I j$) and to satisfy $(\mathrm{PMS}_3)$ ($\exists i \in I,\, \mu(i) > 0$). Proposition 6.7 omits both $\Lambda(X, \mathbf{2}) \in \mathrm{Set}^{\mathrm{se}}(I, X, \mathbf{2})$ (refuted on `PUnit` with `Fin 3` where two indices represent the constant-1 function) and the existence of $i \in I$ with $\mathsf{f}_i(x_0) = 1$ (refuted on `Fin 2` with $x_0 = 0$ and the two total functions $(0,0),(0,1)$).
   - **Disproofs** (`DiracPreMeasure.lean`): `Papers.arxiv_2207_08684.BishopMeasure.dirac2_counterexample_not_isSet`, `Papers.arxiv_2207_08684.BishopMeasure.dirac2_counterexample_not_pms3`.
   - **Sharp repairs & non-vacuity witness** (`DiracPreMeasure.lean`): `Papers.arxiv_2207_08684.BishopMeasure.deltaComplFamily_isComplementedSet_iff`, `Papers.arxiv_2207_08684.BishopMeasure.deltaComplFamily_isComplementedSet`, `Papers.arxiv_2207_08684.BishopMeasure.diracPartialPreMeasure`, `Papers.arxiv_2207_08684.BishopMeasure.diracPartialPreMeasure_nontrivial_partial`.

3. **Non-negativity of $(\kappa(n))_{n \in \mathbb{N}^+}$ in $(\mathrm{PIS}_5)$ (Section 8, Definition 8.2 and Theorem 8.3; Section 9, Theorem 9.9; Section 10, Theorem 10.6, `PetrakisZeuner.tex`, `arXiv:2207.08684v4`)**:
   In Definition 8.2, clause $(\mathrm{PIS}_5)$ quantifies over arbitrary sequences $\kappa \colon \mathbb{N}^+ \to I$ with $\sum_{n=1}^\infty \int \kappa(n) < \int i$, omitting the non-negativity hypothesis $\mathsf{f}_{\kappa(n)} \ge 0$ present in the Bishop-Cheng axiom $(\mathrm{BCIS}_2)$ (Section 8). Without non-negativity, all three main pre-integration space constructions fail (using a negative first term plus constant nonzero zero-integral tail terms whose pointwise series diverges on the support).
   - **Disproofs of `PreIntegrationSpace.UnrepairedPIS5`**: `Papers.arxiv_2207_08684.BishopMeasure.lcms_unrepaired_pis5_false` (`LocallyCompactMetric.lean`), `Papers.arxiv_2207_08684.BishopMeasure.simple_unrepaired_pis5_false` (`SimpleFunction.lean`), `Papers.arxiv_2207_08684.BishopMeasure.canon_not_unrepairedPIS5_of_not` and `Papers.arxiv_2207_08684.BishopMeasure.canon_unrepaired_pis5_false` (`CanonicallyIntegrable.lean`).
   - **Sharp repairs**: `Papers.arxiv_2207_08684.BishopMeasure.PreIntegrationSpace` (`PreIntegration.lean`, requiring `∀ n : ℕ+, (family.partialFun (κ n)).IsNonneg` in `pis5`), `Papers.arxiv_2207_08684.BishopMeasure.lcmsPreIntegrationSpace` (`LocallyCompactMetric.lean`), `Papers.arxiv_2207_08684.BishopMeasure.simplePreIntegrationSpaceStar` / `simplePreIntegrationSpace` (`SimpleFunction.lean`), and `Papers.arxiv_2207_08684.BishopMeasure.canonPreIntegrationSpace` (`CanonicallyIntegrable.lean`).

4. **Notation slip $\lambda_1^0(j)$ for $\lambda_0^1(j)$ in Lemma 9.8(ii) (Section 9, `PetrakisZeuner.tex`, `arXiv:2207.08684v4`)**:
   In Lemma 9.8, condition (ii) prints $\forall_{x \in \lambda_1^0(j)}(\mathsf{f}_v(x) > \varepsilon)$, where $\lambda_1^0$ is the negative-part transport modulus from Definition 5.3 rather than a subset of $X$; the intended subset is the positive part $\lambda_0^1(j)$ (matching the corresponding result in Bishop–Bridges, Chapter 6). Interpreting $\lambda_1^0(j)$ as the negative subset $\lambda_0^0(j)$ fails on the 2-element complemented pre-measure space `negCEPreMeasure` over `Fin 2` ($\{(\emptyset, \{0,1\}), (\{0\}, \{1\})\}$, Dirac mass at `0`) with $v = 1 \cdot \chi_{\{0\}}$, $c = 1$, $i = (\{0\}, \{1\})$, $\varepsilon = 1/4$, where $1 \in \lambda_0^0(j)$ and $\mathsf{f}_v(1) = 0 \le 1/4$ for every $j$.
   - **Disproof** (`SimpleApprox.lean`): `Papers.arxiv_2207_08684.BishopMeasure.exists_neg_subset_of_le_const_false`.
   - **Sharp repair** (`SimpleApprox.lean`): `Papers.arxiv_2207_08684.BishopMeasure.exists_pos_subset_of_le_const` and `Papers.arxiv_2207_08684.BishopMeasure.PreMeasureSpace.exists_pos_subset_of_le_const`, stated on `(M.complSubset j).pos` ($\lambda_0^1(j)$).

## Module Breakdown

| Module | Lines |
| :--- | ---: |
| `Papers/arxiv_2207_08684/BishopSubset.lean` | 637 |
| `Papers/arxiv_2207_08684/ComplementedSubset.lean` | 929 |
| `Papers/arxiv_2207_08684/SubsetFamily.lean` | 764 |
| `Papers/arxiv_2207_08684/ComplementedFamily.lean` | 782 |
| `Papers/arxiv_2207_08684/PreMeasure.lean` | 1,016 |
| `Papers/arxiv_2207_08684/DiracPreMeasure.lean` | 1,489 |
| `Papers/arxiv_2207_08684/PreIntegration.lean` | 1,329 |
| `Papers/arxiv_2207_08684/LocallyCompactMetric.lean` | 1,106 |
| `Papers/arxiv_2207_08684/SimpleCore.lean` | 1,167 |
| `Papers/arxiv_2207_08684/SimpleDisjoint.lean` | 1,084 |
| `Papers/arxiv_2207_08684/SimpleApprox.lean` | 779 |
| `Papers/arxiv_2207_08684/SimpleFunction.lean` | 1,228 |
| `Papers/arxiv_2207_08684/CanonicalCore.lean` | 995 |
| `Papers/arxiv_2207_08684/CanonicalOps.lean` | 722 |
| `Papers/arxiv_2207_08684/CanonicalAbsCut.lean` | 858 |
| `Papers/arxiv_2207_08684/CanonicallyIntegrable.lean` | 1,322 |
| `Papers/arxiv_2207_08684/PreIntNorm.lean` | 682 |
| `Papers/arxiv_2207_08684/L1Completion.lean` | 514 |
| `Papers/arxiv_2207_08684.lean` | 213 |
| **Total (`Papers/arxiv_2207_08684*`)** | **17,616** |
