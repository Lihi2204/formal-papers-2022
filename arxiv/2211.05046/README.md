# Proper Holomorphic Embeddings of Complements of Cantor Sets in $\mathbb{C}^2$ (`arXiv:2211.05046v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Extended explanation of Orevkov's paper on proper holomorphic embeddings of complements of Cantor sets in $\Bbb C^2$ and a discussion of their measure*
- **Author(s)**: Giovanni Domenico Di Salvo (Giovanni D. Di Salvo)
- **Copyright**: Copyright © 2022 Giovanni Domenico Di Salvo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.05046 (`arXiv:2211.05046v3`); DOI: `10.48550/arXiv.2211.05046v2`; arXiv `math.CV` (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization establishes, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), the main theorem and full supporting construction of Giovanni D. Di Salvo's exposition (`arXiv:2211.05046v3`) of S. Yu. Orevkov's theorem:

> **Theorem 1.1 (`exists_cantorSet_zero_dimH_proper_holomorphic_embedding`):** There exists a closed Cantor set $C \subset \overline{\mathbb{C}}$ of Hausdorff dimension zero ($\dim_H(C) = 0$) and a proper holomorphic (complex-analytic) smooth embedding $\gamma : \overline{\mathbb{C}} \setminus C \hookrightarrow \mathbb{C}^2$.

All declarations live in `namespace Papers.arxiv_2211_05046` and are stated on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:
- the Riemann sphere $\overline{\mathbb{C}}$ is modeled by `OnePoint ℂ` equipped with its complex-analytic manifold structure (`𝓘(ℂ, ℂ)`) and spherical metric `sphericalDistC`;
- $\mathbb{C}^2$ is modeled by `EuclideanSpace ℂ (Fin 2)` (with an explicit complex-analytic diffeomorphism `complex2DiffeomorphProd` to `ℂ × ℂ`);
- Cantor sets (`IsCantorSet`) are characterized via homeomorphism to Mathlib's `cantorSet` and Brouwer's topological characterization (`isCantorSet_iff_brouwer`);
- Hausdorff measure and dimension use `MeasureTheory.Measure.hausdorffMeasure` and `dimH`;
- holomorphicity, immersions, properness, and analytic embeddings use `MDifferentiable`, `ContMDiff ... ω`, `Manifold.IsImmersion`, `IsProperMap`, and `Manifold.IsSmoothEmbedding`.

## Module Structure

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2211_05046.SphericalCantor` | Section 2 (Sections 2.1–2.3: Cantor sets, spherical distance, boundedness) | `IsCantorSet`, `isCantorSet_iff_brouwer`, `stereographicSphereHomeomorph`, `sphericalDistRn`, `sphericalDistC`, `sphericalDistC2`, `compDiam`, `IsOnePointBounded` |
| `Papers.arxiv_2211_05046.RationalMap` | Section 2.3, Remark 2.1 (rational fibers, simple poles, and perturbations) | `fibK`, `shearTerm`, `ComplexRatMap`, `sum_fiberMult_eq_deg`, `exists_perturbed_simple_fiber`, `hasSimplePoles_iff_card_poleFinset_eq_deg`, `exists_perturbed_disjoint_fiber` |
| `Papers.arxiv_2211_05046.PoleDiskDecomp` | Section 2.3, Lemma 2.2 (punctured-disk decomposition near poles) | `ComplexRatMap.exists_puncturedDisk_decomp_of_hasSimplePoles` |
| `Papers.arxiv_2211_05046.RationalRecurrence` | Section 2.3, Lemma 2.1 (recursive rational sequence and generic perturbations) | `ratPolyPair`, `IsGenericPrefix`, `ratMapOfGeneric`, `disjoint_poleFinset_ratMapOfGeneric_succ`, `poleFinset_ratMapOfGeneric_ssubset_add_two`, `infty_mem_poleFinset_ratMapOfGeneric_iff_even`, `exists_perturbed_seq_lemma_tech` |
| `Papers.arxiv_2211_05046.EmbeddingStability` | Sections 3.2, 4.2 (Remark 4.1), 4.4 (stability, exhaustion shells, one-point extension) | `c2`, `complex2DiffeomorphProd`, `exists_embedding_stability_delta`, `affineDomain`, `liftFromAffine`, `isSmoothEmbedding_liftFromAffine_of_isProperMap`, `exhaustionLayer`, `tendsto_exhaustionLayer_atTop`, `isProperMap_of_exhaustion_shell_lower_bound`, `onePointExtend`, `continuous_onePointExtend_of_isProperMap` |
| `Papers.arxiv_2211_05046.ShearCurves` | Sections 2.3, 3.1–3.2 (shears, $\gamma_n$ coordinate recurrence, pole counts) | `diskD`, `cylV`, `cylH`, `unionCyl`, `bidiskB`, `shearHol`, `shearMap`, `shearExt`, `gammaMap`, `curveA`, `gammaMap_eq_ratPair`, `gammaMap_preimage_infty_ssubset_succ`, `isSmoothEmbedding_gammaHolOnRegular` |
| `Papers.arxiv_2211_05046.CurveComponents` | Sections 3.1–3.3, Propositions 3.1–3.2 (disk decompositions and pair-of-pants splitting) | `deltaSet`, `compactK`, `deltaPoleComponent`, `HasPoleDiskDecomp`, `exists_radius_hasPoleDiskDecomp`, `HasPoleDiskDecomp.curve_components`, `HasPairOfPantsStep`, `exists_radius_prop_monotone` |
| `Papers.arxiv_2211_05046.CantorDimension` | Sections 4.1, 4.3–4.4 (Cantor set $C$, zero Hausdorff dimension, pole closure) | `cantorSetC`, `isCantorSet_cantorSetC`, `cantorSetC_eq_closure_iUnion_poles`, `hausdorffMeasure_cantorSetC_eq_zero`, `dimH_cantorSetC_eq_zero`, `dimH_affine_cantorSetC_eq_zero` |
| `Papers.arxiv_2211_05046.ParameterTower` | Section 3.4, Proposition 3.3 & Remark 3.1 (parameter tower and shear estimates) | `iterShearRange`, `IsOrevkovTower`, `exists_orevkovTower`, `exists_parameters_prop_epsss`, `IsOrevkovTower.norm_iterShearRange_sub_self_lt`, `IsOrevkovTower.tail_shell_lower_bound` |
| `Papers.arxiv_2211_05046.MainTheorem` | Sections 1.1 (Theorem 1.1), 4.2, 4.4 (proper holomorphic embedding $\gamma$) | `cantorDomain`, `gammaAffineLimit`, `gammaLimit`, `IsOrevkovTower.differentiableOn_gammaAffineLimit`, `IsOrevkovTower.isProperMap_gammaLimit`, `IsOrevkovTower.isSmoothEmbedding_gammaLimit`, `IsOrevkovTower.preimage_infty_onePointExtend_gammaLimit`, `exists_cantorSet_zero_dimH_proper_holomorphic_embedding`, `exists_cantorSet_zero_dimH_proper_holomorphic_embedding_prod` |

## Formalization Notes

- All statements from `arXiv:2211.05046v3` (Theorem 1.1, Lemmas 2.1–2.2, Propositions 3.1–3.3, and supporting characterizations) are formalized directly without material weakening or omitted hypotheses.
- Theorem 1.1 is proved both in the canonical `EuclideanSpace ℂ (Fin 2)` carrier (`exists_cantorSet_zero_dimH_proper_holomorphic_embedding`) and transferred to `ℂ × ℂ` via the complex-analytic diffeomorphism `complex2DiffeomorphProd` (`exists_cantorSet_zero_dimH_proper_holomorphic_embedding_prod`).
- Zero Hausdorff dimension of the Cantor set $C \subset \overline{\mathbb{C}}$ is established both in the spherical metric on `OnePoint ℂ` (`dimH_cantorSetC_eq_zero`) and for its finite trace `OnePoint.some ⁻¹' C` in `ℂ` (`dimH_affine_cantorSetC_eq_zero`).
