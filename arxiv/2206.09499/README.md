# Formalization of `arXiv:2206.09499`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Bisecting horn angles** by Sergiy Koshkin (`arXiv:2206.09499v1`).

## Source & Attribution

- **Title**: *Bisecting horn angles*
- **Author(s)**: Sergiy Koshkin
- **Copyright**: Copyright © 2022 Sergiy Koshkin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.09499 (`arXiv:2206.09499v1`); DOI: https://doi.org/10.1080/07468342.2020.1700745; College Mathematics Journal 51 (2020) no. 2, 124-131
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, theorems, geometric constructions, and corollaries in `main.tex` (`arXiv:2206.09499v1`), which analyzes metric and conformal bisections of planar horn angles formed by lines and circles (`main.tex` line 201; Pfeiffer's general analytic-arc theory mentioned qualitatively on line 222 is not stated or proved in the paper). Every declaration in `Papers.arxiv_2206_09499` is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.

## Formalization Notes

None.

## Module and Source Map

| Source section / label | Lean module | Main declarations |
| :--- | :--- | :--- |
| Top-level umbrella export | `Papers/arxiv_2206_09499.lean` | Re-exports `HornAngle`, `MetricBisection`, `ConformalBisection`, and `KasnerInvariant` |
| Section 2, Definition 1 (line 125) & conic loci | `Papers/arxiv_2206_09499/HornAngle.lean` | `affineLine`, `infDist_affineLine_eq_abs_inner`, `infDist_sphere_eq_abs_dist_sub_radius`, `isTangentAt_affineLine_iff`, `IsMetricBisector`, `metricBisectorLocus`, `metricBisectorInRegion`, `genCircle`, `genCircleCurve`, `planarSignedCurvature_genCircleCurve`, `parabolaLocus`, `focalEllipseLocus`, `hyperbolaBranchLocus`, `focalEllipseLocus_eq_axisEllipseBoundary` |
| Section 2, Theorem 1 (lines 115–134, 165) | `Papers/arxiv_2206_09499/MetricBisection/LineCircle.lean` | `mem_metricBisectorLocus_affineLines_iff`, `angleBisector_mem_metricBisectorLocus`, `angleBisector_isMetricBisector`, `mem_metricBisectorLocus_affineLines_eq_angleBisector`, `rectilinear_circularArc_midpoint_mem`, `rectilinear_perpChord_midpoint_eq`, `lineCircleHornRegion`, `line_circle_metricBisector_symptom`, `parabolaLocus_subset_lineCircleHornRegion`, `theorem1_line_circle_metricBisector`, `theorem1_parabola_geometry`, `metricBisectorInRegion_line_circle_exterior`, `parabolaBisectorCurve`, `isMetricBisector_range_parabolaBisectorCurve` |
| Section 2, Theorem 2 (, lines 137–152) | `Papers/arxiv_2206_09499/MetricBisection/CircleCircle.lean` | `sameSideCircleHornRegion`, `focalEllipseLocus_subset_sameSideCircleHornRegion`, `theorem2_circle_circle_sameSide_metricBisector`, `theorem2_sameSide_majorAxis_vertex`, `oppSideCircleHornRegion`, `hyperbolaBranchLocus_subset_oppSideCircleHornRegion`, `theorem2_circle_circle_oppSide_metricBisector`, `theorem2_oppSide_transverseAxis_vertex`, `mem_hyperbolaBranchLocus_iff_coord`, `mem_hyperbolaBranchLocus_eq_radius_iff_coord` |
| Section 2, Pappus chain (line 163) | `Papers/arxiv_2206_09499/MetricBisection/PappusChain.lean` | `pappusChain_center_mem_focalEllipseLocus`, `pappusChain_center_mem_focalEllipseLocus_of_isTangent`, `pappusChainCircle`, `exists_pappusChain`, `pappusChain_sequence_centers_mem_focalEllipseLocus` |
| Section 2, wavefront envelopes & alternative bisectors (lines 165–176) | `Papers/arxiv_2206_09499/MetricBisection/EnvelopesAndWitnesses.lean` | `wavefront_circle_isTangentAt_of_metricBisector`, `wavefront_circle_isTangent_sameSide_of_metricBisector`, `wavefront_circle_isExtTangent_oppSide_of_metricBisector`, `verticalMidpoint_endpoints_mem`, `verticalBisector_not_mem_parabolaLocus`, `circularArcMidpoint_endpoints_mem`, `circularArcBisector_not_mem_parabolaLocus`, `metricBisection_nonvacuous_witness` |
| Section 2, umbrella export | `Papers/arxiv_2206_09499/MetricBisection.lean` | Re-exports `LineCircle`, `CircleCircle`, `PappusChain`, and `EnvelopesAndWitnesses` |
| Section 3, Schwarz reflection, Definition 2 & Theorem 3 (lines 184–218) | `Papers/arxiv_2206_09499/ConformalBisection/SchwarzReflection.lean` | `lineReflection`, `lineReflection_involutive`, `dist_lineReflection`, `genCircleReflection`, `genCircleReflection_involutive`, `genCircleReflection_of_mem_genCircle`, `genCircleReflection_inside_outside`, `inversion_tangentLine_rightAngle`, `image_affineLine_inversion_eq`, `inversion_maps_quadLocus_iff`, `inversion_maps_sphere_not_through_center`, `inversion_maps_affineLine_through_center`, `inversion_maps_affineLine_not_through_center`, `inversion_maps_sphere_through_center`, `genCircleReflection_maps_genCircle_iff`, `IsConformalBisector`, `IsConformalBisector.symm`, `theorem3_conformalBisector_iff`, `conformalBisector_line_circle_radius`, `conformalBisector_sameSide_harmonicMean`, `genCircleReflection_antipodal_sameSide`, `conformalBisector_oppSide_signedCurvature`, `conformalDouble_isConformalBisector` |
| Section 3, geometric uniqueness & conformal `n`-section (lines 218–220) | `Papers/arxiv_2206_09499/ConformalBisection/UniquenessAndNSection.lean` | `lineReflection_maps_genCircle_iff_eq`, `inversion_maps_genCircle_iff_eq`, `conformalNSectionCurvature`, `conformalNSection_isConformalBisector`, `conformalNSection_lineCircle_radius`, `conformalNSection_sameSide_radius`, `conformalNSection_oppSide_radius`, `conformalNSectionCurvature_two_eq`, `conformalTrisection_radii` |
| Section 3, vertex curvature agreement & witnesses (line 222) | `Papers/arxiv_2206_09499/ConformalBisection/VertexCurvature.lean` | `planarSignedCurvature_parabola_eq`, `planarSignedCurvature_parabola_vertex`, `ellipticBisectorCurve`, `range_ellipticBisectorCurve_eq_focalEllipseLocus`, `planarSignedCurvature_ellipticBisectorCurve_zero`, `hyperbolicBisectorCurve`, `range_hyperbolicBisectorCurve_eq_hyperbolaBranchLocus`, `range_hyperbolicBisectorCurve_eq_affineLine_of_eq`, `planarSignedCurvature_hyperbolicBisectorCurve_zero`, `parabolaLocus_ne_genCircle`, `focalEllipseLocus_ne_genCircle`, `hyperbolaBranchLocus_ne_genCircle`, `conformalBisection_nonvacuous_witness` |
| Section 3, conformal bisection umbrella | `Papers/arxiv_2206_09499/ConformalBisection.lean` | Re-exports `SchwarzReflection`, `UniquenessAndNSection`, and `VertexCurvature` |
| Section 3, Kasner's conformal invariant basics (line 224) | `Papers/arxiv_2206_09499/KasnerInvariant/Basic.lean` | `arclengthDerivCurvature`, `arclengthDerivCurvature_genCircleCurve`, `differentiableAt_planarSignedCurvature`, `arclengthDerivCurvature_comp_of_pos`, `arclengthDerivCurvature_comp_of_neg`, `kasnerConformalInvariant`, `kasnerConformalInvariant_symm`, `kasnerConformalInvariant_comp_of_pos`, `kasnerConformalInvariant_comp_of_neg`, `kasnerConformalInvariant_comp_of_pos_pair`, `curvature_diff_not_conformal_invariant`, `kasnerConformalInvariant_const_add_smul_planarRot`, `planeToComplex` |
| Section 3, conformal transformation laws & `ConformalAt` invariance (line 224) | `Papers/arxiv_2206_09499/KasnerInvariant/ConformalLaws.lean` | `planarSignedCurvature_holomorphic_comp`, `arclengthDerivCurvature_holomorphic_comp`, `kasnerConformalInvariant_holomorphic_comp`, `planarSignedCurvature_antiholomorphic_comp`, `arclengthDerivCurvature_antiholomorphic_comp`, `kasnerConformalInvariant_antiholomorphic_comp`, `abs_kasnerConformalInvariant_antiholomorphic_comp`, `conformalAt_preserves_angle`, `analyticAt_or_analyticAt_comp_star_of_conformalAt`, `kasnerConformalInvariant_conformalAt_of_orientPres`, `kasnerConformalInvariant_conformalAt_of_orientRev`, `abs_kasnerConformalInvariant_conformalAt_comp`, `conformalAt_inversion`, `abs_planarSignedCurvature_sub_genCircleCurve_conformalAt` |
| Section 3, Kasner invariant non-vacuity witnesses (line 224) | `Papers/arxiv_2206_09499/KasnerInvariant/Witnesses.lean` | `kasnerConformalInvariant_nonvacuous_witness`, `kasnerConformalInvariant_nonvacuous_shift_witness`, `kasnerConformalInvariant_conformalAt_nonvacuous_witness` |
| Section 3, Kasner invariant umbrella | `Papers/arxiv_2206_09499/KasnerInvariant.lean` | Re-exports `Basic`, `ConformalLaws`, and `Witnesses` |

## Verification

- Build: `lake build`
- Lint & axioms: `lake exe runLinter --no-build`
- Module system: `lake env .lake/build/bin/module-system 'Papers.arxiv_2206_09499'`
