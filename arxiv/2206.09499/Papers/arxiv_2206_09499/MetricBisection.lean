module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Koshkin, "Bisecting horn angles",
   arXiv:2206.09499 (v1), https://arxiv.org/abs/2206.09499, DOI:
   https://doi.org/10.1080/07468342.2020.1700745. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09499.MetricBisection.LineCircle
public import Papers.arxiv_2206_09499.MetricBisection.CircleCircle
public import Papers.arxiv_2206_09499.MetricBisection.PappusChain
public import Papers.arxiv_2206_09499.MetricBisection.EnvelopesAndWitnesses

/-!
# Metric Bisection of Rectilinear and Horn Angles

This umbrella module re-exports the formalization of Section 2 of Sergiy Koshkin's
*Bisecting horn angles* (`arXiv:2206.09499`) on `EuclideanSpace ℝ (Fin 2)` under standard Lean
axioms across four submodules:

- `Papers.arxiv_2206_09499.MetricBisection.LineCircle`: rectilinear angle bisectors
  (`mem_metricBisectorLocus_affineLines_iff`, `angleBisector_mem_metricBisectorLocus`,
  `angleBisector_isMetricBisector`, `mem_metricBisectorLocus_affineLines_eq_angleBisector`,
  `metricBisectorInRegion_affineLines_eq_angleBisector`, `rectilinear_circularArc_midpoint_mem`,
  `rectilinear_perpChord_midpoint_eq`, `rectilinear_perpChord_orth`,
  `rectilinear_perpChord_midpoint_mem`) and line-circle horn angles (Theorem 1:
  `lineCircleHornRegion`, `line_circle_metricBisector_symptom`,
  `parabolaLocus_subset_lineCircleHornRegion`, `theorem1_line_circle_metricBisector`,
  `theorem1_parabola_geometry`, `dist_focus_ge_of_mem_parabolaLocus`,
  `metricBisectorInRegion_line_circle_exterior`, `parabolaBisectorCurve`,
  `isMetricBisector_range_parabolaBisectorCurve`).
- `Papers.arxiv_2206_09499.MetricBisection.CircleCircle`: circle-circle horn angles (Theorem 2:
  `sameSideCircleHornRegion`, `focalEllipseLocus_subset_sameSideCircleHornRegion`,
  `theorem2_circle_circle_sameSide_metricBisector`, `oppSideCircleHornRegion`,
  `hyperbolaBranchLocus_subset_oppSideCircleHornRegion`,
  `theorem2_circle_circle_oppSide_metricBisector`, `mem_hyperbolaBranchLocus_iff_coord`,
  `mem_hyperbolaBranchLocus_eq_radius_iff_coord`).
- `Papers.arxiv_2206_09499.MetricBisection.PappusChain`: Archimedes's arbelos and Pappus chain
  (`pappusChain_center_mem_focalEllipseLocus`,
  `pappusChain_center_mem_focalEllipseLocus_of_isTangent`, `pappusChainCircle`,
  `exists_pappusChain`, `pappusChain_sequence_centers_mem_focalEllipseLocus`).
- `Papers.arxiv_2206_09499.MetricBisection.EnvelopesAndWitnesses`: wavefront envelope tangency,
  alternative bisectors (`wavefront_circle_isTangentAt_of_metricBisector`,
  `wavefront_circle_isTangent_sameSide_of_metricBisector`,
  `wavefront_circle_isExtTangent_oppSide_of_metricBisector`, `verticalMidpoint_endpoints_mem`,
  `verticalBisector_not_mem_parabolaLocus`, `circularArcMidpoint_endpoints_mem`,
  `circularArcBisector_not_mem_parabolaLocus`), and non-vacuity witnesses
  (`metricBisection_nonvacuous_witness`).

## Main declarations

- `Papers.arxiv_2206_09499.mem_metricBisectorLocus_affineLines_iff`,
  `Papers.arxiv_2206_09499.angleBisector_mem_metricBisectorLocus`,
  `Papers.arxiv_2206_09499.angleBisector_isMetricBisector`,
  `Papers.arxiv_2206_09499.mem_metricBisectorLocus_affineLines_eq_angleBisector`,
  `Papers.arxiv_2206_09499.metricBisectorInRegion_affineLines_eq_angleBisector`,
  `Papers.arxiv_2206_09499.rectilinear_circularArc_midpoint_mem`,
  `Papers.arxiv_2206_09499.rectilinear_perpChord_midpoint_eq`,
  `Papers.arxiv_2206_09499.rectilinear_perpChord_orth`,
  `Papers.arxiv_2206_09499.rectilinear_perpChord_midpoint_mem`.
- `Papers.arxiv_2206_09499.lineCircleHornRegion`,
  `Papers.arxiv_2206_09499.line_circle_metricBisector_symptom`,
  `Papers.arxiv_2206_09499.parabolaLocus_subset_lineCircleHornRegion`,
  `Papers.arxiv_2206_09499.theorem1_line_circle_metricBisector`,
  `Papers.arxiv_2206_09499.theorem1_parabola_geometry`,
  `Papers.arxiv_2206_09499.dist_focus_ge_of_mem_parabolaLocus`,
  `Papers.arxiv_2206_09499.metricBisectorInRegion_line_circle_exterior`,
  `Papers.arxiv_2206_09499.parabolaBisectorCurve`,
  `Papers.arxiv_2206_09499.isMetricBisector_range_parabolaBisectorCurve`.
- `Papers.arxiv_2206_09499.sameSideCircleHornRegion`,
  `Papers.arxiv_2206_09499.focalEllipseLocus_subset_sameSideCircleHornRegion`,
  `Papers.arxiv_2206_09499.theorem2_circle_circle_sameSide_metricBisector`,
  `Papers.arxiv_2206_09499.oppSideCircleHornRegion`,
  `Papers.arxiv_2206_09499.hyperbolaBranchLocus_subset_oppSideCircleHornRegion`,
  `Papers.arxiv_2206_09499.theorem2_circle_circle_oppSide_metricBisector`,
  `Papers.arxiv_2206_09499.mem_hyperbolaBranchLocus_iff_coord`,
  `Papers.arxiv_2206_09499.mem_hyperbolaBranchLocus_eq_radius_iff_coord`.
- `Papers.arxiv_2206_09499.pappusChain_center_mem_focalEllipseLocus`,
  `Papers.arxiv_2206_09499.pappusChain_center_mem_focalEllipseLocus_of_isTangent`,
  `Papers.arxiv_2206_09499.pappusChainCircle`,
  `Papers.arxiv_2206_09499.exists_pappusChain`,
  `Papers.arxiv_2206_09499.pappusChain_sequence_centers_mem_focalEllipseLocus`.
- `Papers.arxiv_2206_09499.wavefront_circle_isTangentAt_of_metricBisector`,
  `Papers.arxiv_2206_09499.wavefront_circle_isTangent_sameSide_of_metricBisector`,
  `Papers.arxiv_2206_09499.wavefront_circle_isExtTangent_oppSide_of_metricBisector`,
  `Papers.arxiv_2206_09499.verticalMidpoint_endpoints_mem`,
  `Papers.arxiv_2206_09499.verticalBisector_not_mem_parabolaLocus`,
  `Papers.arxiv_2206_09499.circularArcMidpoint_endpoints_mem`,
  `Papers.arxiv_2206_09499.circularArcBisector_not_mem_parabolaLocus`.
- `Papers.arxiv_2206_09499.metricBisection_nonvacuous_witness`.

## Source correspondence

- `main.tex` (`arXiv:2206.09499`), Section 2:
  - Rectilinear angle bisector and alternative bisectors (Figures 1(a), 4(a)):
    `mem_metricBisectorLocus_affineLines_iff`, `angleBisector_mem_metricBisectorLocus`,
    `angleBisector_isMetricBisector`, `mem_metricBisectorLocus_affineLines_eq_angleBisector`,
    `metricBisectorInRegion_affineLines_eq_angleBisector`, `rectilinear_circularArc_midpoint_mem`,
    `rectilinear_perpChord_midpoint_eq`, `rectilinear_perpChord_orth`,
    `rectilinear_perpChord_midpoint_mem`.
  - Line-circle geometric symptom and Theorem 1 (Figures 1(b), 2(a)): `lineCircleHornRegion`,
    `line_circle_metricBisector_symptom`, `parabolaLocus_subset_lineCircleHornRegion`,
    `theorem1_line_circle_metricBisector`, `theorem1_parabola_geometry`,
    `dist_focus_ge_of_mem_parabolaLocus`, `metricBisectorInRegion_line_circle_exterior`,
    `parabolaBisectorCurve`, `isMetricBisector_range_parabolaBisectorCurve`.
  - Circle-circle Theorem 2 (, Figures 2(b), 3(a)): `sameSideCircleHornRegion`,
    `focalEllipseLocus_subset_sameSideCircleHornRegion`,
    `theorem2_circle_circle_sameSide_metricBisector`, `oppSideCircleHornRegion`,
    `hyperbolaBranchLocus_subset_oppSideCircleHornRegion`,
    `theorem2_circle_circle_oppSide_metricBisector`, `mem_hyperbolaBranchLocus_iff_coord`,
    `mem_hyperbolaBranchLocus_eq_radius_iff_coord`.
  - Archimedes's arbelos and Pappus chain (Figure 3(b)): `pappusChain_center_mem_focalEllipseLocus`,
    `pappusChain_center_mem_focalEllipseLocus_of_isTangent`, `pappusChainCircle`,
    `exists_pappusChain`, `pappusChain_sequence_centers_mem_focalEllipseLocus`.
  - Alternative bisectors and wavefront envelope property (Figures 4(a), 4(b)):
    `wavefront_circle_isTangentAt_of_metricBisector`,
    `wavefront_circle_isTangent_sameSide_of_metricBisector`,
    `wavefront_circle_isExtTangent_oppSide_of_metricBisector`, `verticalMidpoint_endpoints_mem`,
    `verticalBisector_not_mem_parabolaLocus`, `circularArcMidpoint_endpoints_mem`,
    `circularArcBisector_not_mem_parabolaLocus`.

## Formalization Notes

None.
-/
