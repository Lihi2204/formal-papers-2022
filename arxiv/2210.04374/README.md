# The Fermat--Torricelli Problem in the Case of Three-Point Sets in Normed Planes (`arXiv:2210.04374`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Daniil A. Ilyukhin**, *"The Fermat--Torricelli problem in the case of three-point sets in normed planes"* (`arXiv:2210.04374`, submitted 2022-10-09).

## Source & Attribution

- **Title**: *The Fermat-Torricelli problem in the case of three-point sets in normed planes*
- **Author(s)**: Daniil A. Ilyukhin (`D. A. Ilyukhin`)
- **Copyright**: Copyright © 2022 D. A. Ilyukhin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.04374 (`arXiv:2210.04374v1`); arXiv math.MG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, propositions, theorems, remarks, and geometric examples in Sections 1–4 of the compiled TeX manuscript (`main.tex`) are formalized in `namespace Papers.arxiv_2210_04374` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorem axioms and zero open-conjecture hypotheses.

Canonical shared carriers used throughout include `Metric.fermatSteinerSum` and `Metric.fermatSteinerSet` (`PaperLib.Geometry.FermatSteiner.SteinerProblem`), `TauCeti.dualitySet` (`TauCeti.Analysis.Normed.Module.DualitySet`), `StrongDual ℝ E` and `StrictConvexSpace ℝ E` (`Mathlib`), `EuclideanGeometry.angle` (`Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine`), `Polygon.regularOfInradius` (`PaperLib.Geometry.Polygon.Regular.Inradius`), and `Convex.MinkowskiNormedSpace` (`PaperLib.Geometry.Convex.MinkowskiNorm`).

## Module Map

- **`Papers/arxiv_2210_04374/Basic.lean`** (Sections 1 & 2):
  Fermat–Torricelli objective `ftSum`, solution locus `ftSet`, and point predicate `IsFermatTorricelliPoint`; nonemptiness, compactness, and convexity in finite-dimensional real normed spaces (`ftSet_nonempty_compact_convex`); norming functionals `IsNormingFunctional` and the dual equilibrium criterion outside `A` (`mem_ftSet_iff_exists_normingFunctional`, `mem_ftSet_image_iff_exists_normingFunctional`, ); supporting cones `ftCone`, the intersection representation (`ftSet_eq_iInter_ftCone`, `ftSet_image_eq_iInter_ftCone`, ), and witness independence (`iInter_ftCone_eq_of_mem_ftSet`); unique median solution for odd collinear configurations (`ftSet_odd_collinear`, ); and the Martini–Swanepoel–Weiss strict-convexity characterization (`ftSet_subsingleton_iff_strictConvexSpace`, `ftSet_singleton_iff_strictConvexSpace`).
- **`Papers/arxiv_2210_04374/PlanarCones.lean`** (Section 2 planar locus structure):
  Convex polygons (`IsConvexPolygon`), nondegenerate convex polygons (`IsNondegenerateConvexPolygon`), and nondegenerate segments (`IsNondegenerateSegment`); unit-sphere slices `unitSlice`, ray cones `IsRayCone`, nondegenerate angles `IsNondegenerateAngle`, the planar cone dichotomy (`ftCone_dichotomy`), and the three-half-space representation (`ftCone_eq_iInter_three_halfSpaces`); and the planar Fermat–Torricelli convex-polygon classification and trichotomy (`isConvexPolygon_ftSet`, `ftSet_trichotomy`, ).
- **`Papers/arxiv_2210_04374/UniquenessCriterion.lean`** (Section 3):
  Necessary cone conditions when `ftSet A` is a nondegenerate polygon (`isNondegenerateAngle_of_isNondegenerateConvexPolygon_ftSet`, ) or a nondegenerate segment (`exists_isNondegenerateAngle_of_isNondegenerateSegment_ftSet`, `exists_isNondegenerateAngle_of_isNondegenerateSegment_ftSet_card_three`, ); first-type and zero-type unit-sphere elements (`IsFirstTypeElement`, `IsZeroTypeElement`), extreme-point equivalence (`isZeroTypeElement_iff_mem_extremePoints`), consistent triples (`IsConsistentTriple`, ), and the three non-uniqueness conditions (`FirstNonUniquenessCond`, `SecondNonUniquenessCond`, `ThirdNonUniquenessCond`); three-point non-unique realizations (`exists_three_points_polygon_of_firstNonUniquenessCond`, `exists_three_points_segment_of_secondNonUniquenessCond`, `exists_three_points_segment_of_thirdNonUniquenessCond`, , , ); and the planar three-point uniqueness criterion (`subsingleton_ftSet_three_points_iff`, `unique_ftSet_three_points_iff`, ).
- **`Papers/arxiv_2210_04374/LambdaGeometry.lean`** (Section 4 regular $2\lambda$-gon carrier & analytic bounds):
  Regular $2\lambda$-gon `regular2LamPolygon`, unit ball `lambdaNormBall`, centered symmetric convex body witness `isCenteredSymmetricConvexBody_lambdaNormBall`, and Minkowski normed plane `LambdaNormedPlane`; unit-sphere and extreme-point identifications (`sphere_lambdaNormedPlane_eq`, `extremePoints_ball_lambdaNormedPlane_eq`); outward unit normals `edgeOutwardNormal`, dual functionals `edgeSupportDual`, active-edge characterization (`edgeSupportDual_apply_eq_one_iff`), and open-edge norming uniqueness (`eq_edgeSupportDual_of_mem_openSegment`); and the sharp trigonometric inequalities (`arctan_sqrt_four_tan_sq_add_three_lt_and_gt`, `not_exists_int_mul_pi_div_eq_arctan`, `sin_pi_div_le_half_of_six_le`).
- **`Papers/arxiv_2210_04374/LambdaNonUniqueness.lean`** (Section 4 uniqueness classification):
  Zero-type and first-type element characterizations on `LambdaNormedPlane`, exclusion of the first and second non-uniqueness conditions when `¬ (3 ∣ lam)` (`not_firstNonUniquenessCond_lambdaNormedPlane`, `not_secondNonUniquenessCond_lambdaNormedPlane`), exclusion of the third non-uniqueness condition for all `lam ≥ 2` (`not_thirdNonUniquenessCond_lambdaNormedPlane`), full characterization of the first condition (`firstNonUniquenessCond_lambdaNormedPlane_iff`), the three-point uniqueness classification theorem on $\lambda$-normed planes (`subsingleton_ftSet_three_points_lambdaNormedPlane_iff`, `unique_ftSet_three_points_lambdaNormedPlane_iff`), and the Manhattan-plane corollary (`unique_ftSet_three_points_manhattan`).
- **`Papers/arxiv_2210_04374/LambdaTorricelli.lean`** (Section 4 Torricelli points & hexagonal examples):
  Planar $120^\circ$ Torricelli-point predicate `IsTorricelliPoint` (`IsTorricelliPoint.sum_unit_eq_zero`, `IsTorricelliPoint.triangle_angles_lt`), normalized direction `unitVec`, simultaneous vertex alignment (`torricelliPoint_vertex_iff_all_vertex`), the nondegenerate-polygon versus `{p}` dichotomy when `3 ∣ lam` (`ftSet_lambdaNormedPlane_of_torricelliPoint_not_vertex`, `ftSet_lambdaNormedPlane_of_torricelliPoint_vertex`, `ftSet_lambdaNormedPlane_of_torricelliPoint`), and concrete regular-hexagonal equilateral-triangle realizations (`exists_three_points_polygon_hexagonal`, `exists_three_points_singleton_hexagonal`).
- **`Papers/arxiv_2210_04374.lean`**:
  Public umbrella module re-exporting all six modules above.
