# Progress in Invariant and Preserving Transforms for the Ratio of Co-Linear Points in the Desargues Affine Plane Skew Field

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **arXiv:2209.02636v1** (*Boletim da Sociedade Paranaense de Matemática*, 2025).

## Source & Attribution

- **Title**: *Progress in Invariant and Preserving Transforms for the Ratio of Co-Linear Points in the Desargues Affine Plane Skew Field*
- **Creators**: Orgest Zaka, James F. Peters
- **arXiv Identifier**: `arXiv:2209.02636v1` (<https://arxiv.org/abs/2209.02636>)
- **Journal Reference**: *Boletim da Sociedade Paranaense de Matemática* (2025), DOI: <https://doi.org/10.5269/bspm.68800>
- **Copyright**: Copyright (c) 2022 the author(s)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, <https://creativecommons.org/licenses/by/4.0/>; legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Warranty Disclaimer**: Provided without warranties of any kind, as set forth in Section 5 of the CC BY 4.0 Legal Code (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Adaptation Notice**: Adapted (AI-generated Lean 4 formalization) by translating and formalizing the mathematical definitions, propositions, theorems, and proofs from the compiled LaTeX source (`ZakaPeters-ratio-transforms-R13-04Sept.2022.tex`, `arXiv:2209.02636v1`) into Lean 4. No endorsement by the original authors is implied.

## Scope

- Every definition, preliminary property, and main theorem (Theorems 1–14 and Remark) in Sections 1–3 of `arXiv:2209.02636v1` is formalized and proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.
- The geometric constructions in Section 1 and Section 3 are formalized directly on the canonical combinatorial affine plane carrier `Configuration.AffinePlane P L` and collineation group `Configuration.Collineation P L`, equipped with Desargues' axiom (`IsDesarguesAffinePlane P L`), and instantiated on the non-commutative coordinate Desargues affine plane `(Quaternion ℝ × Quaternion ℝ, SkewAffineLine (Quaternion ℝ))`.

## Section-to-Module Mapping

| Paper Section | Content | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section 1 (Preliminaries, Def. 1, Notation 1) | Desargues affine planes, collinearity, dilatations, translations, normal subgroup `T ◁ D` | `Papers/arxiv-2209.02636/DesarguesPlane.lean` | `IsDesarguesAffinePlane`, `IsDilatation`, `IsTranslation`, `translationSubgroup_normal_in_dilatation` |
| Section 1 (Existence & uniqueness of translations and dilatations) | Unique translation between points, commutativity of translations, unique central dilatation | `Papers/arxiv-2209.02636/DesarguesTransforms.lean` | `existsUnique_translation`, `translationBetween_comm`, `existsUnique_centralDilatation` |
| Section 1 (Addition & multiplication algorithms, skew field `(ℓ^{OI}, +, ·)`) | Geometric addition and multiplication on `ℓ^{OI}`, auxiliary-point independence, `DivisionRing` instance | `Papers/arxiv-2209.02636/LineSkewField.lean` | `LinePoint`, `lineAddAux`, `lineMulAux`, `lineAddAux_indep`, `lineMulAux_indep`, `instDivisionRingLinePoint` |
| Section 1 & Section 3 (Induced skew-field isomorphisms) | Skew-field isomorphisms induced by collineations (including dilatations and translations) and parallel projections | `Papers/arxiv-2209.02636/LineSkewFieldIso.lean` | `isoRingEquiv`, `collineationRingEquiv`, `parallelProjRingEquiv` |
| Section 1 & Section 2 (Definitions, preliminary properties, & Theorems 1–8) | 2-point and 3-point ratios in a division ring; inversion identity `ratio3_inv_points`; invariance under natural dilatation, inversion, natural translation, and Möbius transforms | `Papers/arxiv-2209.02636/RatioTransforms.lean` | `ratio2`, `ratio3`, `ratio3_inv_points`, `ratio2_natDilatation`, `ratio2_inversion`, `ratio2_mobius2`, `ratio3_natTranslation`, `ratio3_natDilatation`, `ratio3_inversion`, `ratio3_mobius3`, `ratio2_eq_ratio3_natTranslation` |
| Section 3 (Theorems 9–14 & Remark) | Preservation of 2-point and 3-point ratios under parallel projections, translations, and dilatations (fixed point off or on the line) | `Papers/arxiv-2209.02636/RatioPreserving.lean` | `parallelProj_preserves_ratio2`, `translationSubgroup_preserves_ratio2`, `dilatationSubgroup_preserves_ratio2`, `translationSubgroup_preserves_ratio3`, `parallelProj_preserves_ratio3`, `parallelProj_self_eq_id`, `parallelProj_parallel_eq_translation`, `dilatationSubgroup_preserves_ratio3` |
| Coordinate Model & Non-Vacuity Witnesses | Coordinate Desargues affine plane `(K × K, SkewAffineLine K)`, coordinate-axis `RingEquiv`, and `Quaternion ℝ` witnesses | `Papers/arxiv-2209.02636/DesarguesModel.lean`, `Papers/arxiv-2209.02636/RatioPreserving.lean` | `SkewAffineLine`, `instIsDesarguesAffinePlaneSkewCoord`, `skewCoordXAxisRingEquiv`, `exists_noncomm_desargues_witnesses`, `quaternion_ratio_preservation_nonvacuous` |

## Formalization Notes

- **Natural dilatation invertibility (`ratio2_natDilatation`, `ratio3_natDilatation`)**: Theorems 1 and 5 in `Papers/arxiv_2209_02636/RatioTransforms.lean` include the explicit hypothesis `(hn : (n : K) ≠ 0)`. The proofs in the paper cancel `n⁻¹ * n = 1`, which requires `n ≠ 0` and that the characteristic of the division ring `K` does not divide `n`.
- **Inversion nonzeroness (`ratio2_inversion`, `ratio3_inversion`)**: Theorems 2 and 6 in `Papers/arxiv_2209_02636/RatioTransforms.lean` include the explicit hypothesis `(hP : P ≠ 0)`. The proofs in the paper cancel `P⁻¹ * P = 1`, which requires `P ≠ 0`.
- **Distinct base points in 3-point Möbius transforms (`ratio3_mobius3`)**: Theorem 7 in `Papers/arxiv_2209_02636/RatioTransforms.lean` includes the explicit hypothesis `(hBC : B ≠ C)`, making explicit the distinctness convention needed for `(B - C)⁻¹` to exist and satisfy `μ(B) = I`.
