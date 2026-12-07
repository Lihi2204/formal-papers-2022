# Formalization of `arXiv:2211.15342v4`

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Normal-sized hypercuboids in a given hypercube** by Takashi Hirotsu.

## Source & Attribution

- **Title**: *Normal-sized hypercuboids in a given hypercube*
- **Author(s)**: Takashi Hirotsu
- **Copyright**: Copyright © 2022 Takashi Hirotsu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.15342 (`arXiv:2211.15342v4`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Scope

This formalization covers every definition, proposition, theorem, proof identity, and motivating planar evaluation in `arXiv:2211.15342v4` (`main.tex`). All declarations are placed inside `namespace Papers.arxiv_2211_15342` and re-exported by `Papers/arxiv_2211_15342.lean`.

Hypercubes $H \subset \mathbb{R}^n$ and hypercuboids are modeled directly as subsets of $n$-dimensional Euclidean space `EuclideanSpace ℝ (Fin n)` obtained as images of closed axis-aligned boxes under Euclidean rigid motions (`≃ᵢ`), with volume given by Lebesgue measure `MeasureTheory.volume.real` (reusing `TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace`'s `AffineIsometryEquiv.measurePreserving` via Mazur–Ulam) and uniform $m$-grid subdivisions proved independent of the choice of isometric coordinate frame on $H$ via signed coordinate permutations. Power-sum leading-term limits reuse `PaperLib.Analysis.SpecificLimits.StolzCesaro` (`Filter.tendsto_stolz_cesaro_atTop`).

Every declaration in `Papers.arxiv_2211_15342` is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero `megatheorem` axioms, and zero open-conjecture hypotheses.

## Module and Source Map

All declarations live in `namespace Papers.arxiv_2211_15342`:

| Source section / label | Lean module | Main declarations |
| :--- | :--- | :--- |
| Definition 1 (, lines 43–50) & `[0, 1]^n` reduction (lines 56, 70) | `Papers/arxiv_2211_15342/Grid.lean` | `axisBox`, `scaledCube`, `unitCube`, `IsHypercuboid`, `IsHypercubeOfEdge`, `IsHypercube`, `edgeLength`, `exists_signedPerm_of_image_scaledCube_eq`, `gridHypercuboids`, `gridHypercubes`, `hypercuboidMeanVolumeRatio`, `normalHypercuboidRatio`, `IsNormalSizedHypercuboid`, `IsNormalSizedHypercuboidIn`, `IsNormalSizedHypercuboid.volume_real_eq_of_isHypercubeOfEdge`, `hypercubeMeanVolumeRatio`, `normalHypercubeRatio`, `IsNormalSizedHypercubeIn`, `IsNormalSizedHypercubeIn.volume_real_eq_of_isHypercubeOfEdge`, `hypercuboidMeanVolumeRatio_eq_unitCube`, `hypercubeMeanVolumeRatio_eq_unitCube` |
| Proposition 1 (, lines 78–96), Proposition 2 (, lines 105–119), & finite/asymptotic sum lemmas | `Papers/arxiv_2211_15342/Identities.lean` | `sum_Icc_one_nat_eq`, `sum_Icc_sub_one_nat_eq`, `sum_Icc_sub_mul_nat_eq`, `sum_Icc_sub_pow_eq_sum_Icc_pow`, `sum_Icc_sub_pow_mul_pow_eq`, `tendsto_sum_Icc_pow_div_pow_succ`, `tendsto_add_one_pow_mul_sum_Icc_pow_div`, `tendsto_pow_mul_sum_Icc_pow_div`, `integral_neg_one_to_zero_pow_mul_one_add_pow`, `integral_zero_to_one_pow_mul_one_sub_pow`, `integral_zero_to_one_pow_mul_one_sub_pow_eq_choose`, `sum_alt_div_add_mul_choose`, `four_pow_div_two_mul_add_one_le_centralBinom`, `centralBinom_le_four_pow`, `choose_two_mul_add_one_eq`, `tendsto_linear_rpow_inv_atTop`, `tendsto_choose_two_mul_self_rpow_inv`, `tendsto_oddCentralBinom_rpow_inv`, `tendsto_centralBinom_and_oddCentralBinom_rpow_inv` |
| Motivating planar square problem (lines 39–41), Theorem 1 (, lines 51–64), Theorem 2 (, lines 65–77), Theorem 3 (, lines 97–104), & Euclidean witnesses | `Papers/arxiv_2211_15342/NormalSized.lean` | `hypercuboidMeanVolumeRatio_eq`, `hypercuboidMeanVolumeRatio_eq_one_add_two_div`, `tendsto_hypercuboidMeanVolumeRatio`, `normalHypercuboidRatio_eq`, `IsNormalSizedHypercuboid.volume_real_div_eq`, `IsNormalSizedHypercuboid.volume_real_eq`, `exists_isNormalSizedHypercuboidIn`, `hypercubeMeanVolumeRatio_eq_alternating_sum`, `tendsto_hypercubeMeanVolumeRatio`, `normalHypercubeRatio_eq`, `IsNormalSizedHypercubeIn.volume_real_div_eq`, `IsNormalSizedHypercubeIn.volume_real_eq`, `exists_isNormalSizedHypercubeIn`, `tendsto_hypercubeMeanVolumeRatio_two`, `normalHypercubeRatio_two`, `inv_normalHypercubeRatio_rpow_inv`, `IsNormalSizedHypercubeIn.edgeLength_div_eq`, `tendsto_normalHypercubeRatio_rpow_inv`, `tendsto_edgeLength_div_of_isNormalSizedHypercubeIn`, `rotatedTranslatedSquare`, `rotatedTranslatedSquare_normalSubcuboid`, `rotatedTranslatedSquare_normalSubsquare`, `rotatedSquareWitness`, `skewHypercubeSeq`, `skewNormalSubcubeSeq`, `tendsto_edgeLength_div_skewSeq` |

## Verification

- Build: `lake build`
- Lint & Axiom Audit: `lake exe runLinter --no-build`
- Module System: `lake env .lake/build/bin/module-system 'Papers.arxiv_2211_15342'`
