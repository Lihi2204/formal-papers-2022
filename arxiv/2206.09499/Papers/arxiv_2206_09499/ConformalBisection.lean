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

public import Papers.arxiv_2206_09499.ConformalBisection.SchwarzReflection
public import Papers.arxiv_2206_09499.ConformalBisection.UniquenessAndNSection
public import Papers.arxiv_2206_09499.ConformalBisection.VertexCurvature

/-!
# Conformal Bisection of Horn Angles and Schwarz Reflection

This umbrella module re-exports the formalization of Section 3 (, lines 180–222) of
Sergiy Koshkin's *Bisecting horn angles* (`arXiv:2206.09499`) on `EuclideanSpace ℝ (Fin 2)` under
standard Lean axioms:

1. **Schwarz reflection and conformal bisection**
   (`Papers.arxiv_2206_09499.ConformalBisection.SchwarzReflection`): orthogonal reflection
   `lineReflection V u`, generalized circle reflection `genCircleReflection V u κ`, Thales's
   diameter-circle tangent-line inversion image, Apollonius's circle inversion theorem,
   `IsConformalBisector` (Definition 2) with symmetry (`IsConformalBisector.symm`), Theorem 3
   (`theorem3_conformalBisector_iff`), radius/antipodal formulas, and horn-angle doubling
   (`conformalDouble_isConformalBisector`).
2. **Geometric uniqueness and conformal `n`-section**
   (`Papers.arxiv_2206_09499.ConformalBisection.UniquenessAndNSection`): bidirectional uniqueness
   among all affine lines (`lineReflection_maps_genCircle_iff_eq`) and Euclidean circles
   (`inversion_maps_genCircle_iff_eq`), together with `conformalNSectionCurvature` and its
   rational radius formulas.
3. **Vertex curvature agreement and non-vacuity witnesses**
   (`Papers.arxiv_2206_09499.ConformalBisection.VertexCurvature`): signed curvature of the
   parabolic bisector, elliptic and hyperbolic metric-bisector parametrizations (including the
   equal-radius degenerate line case `range_hyperbolicBisectorCurve_eq_affineLine_of_eq`), vertex
   curvature agreement with conformal bisectors, and `conformalBisection_nonvacuous_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_09499

open AffineSubspace EuclideanGeometry Set
open scoped Real InnerProductSpace EuclideanSpace

end Papers.arxiv_2206_09499
