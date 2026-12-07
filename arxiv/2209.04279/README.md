# The Normal Map as a Vector Field (`arXiv:2209.04279`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Thomas Waters and Matthew Cherrie
- **Title**: *The normal map as a vector field*
- **Source**: `arXiv:2209.04279v1` (*Balkan Journal of Geometry and its Applications*, 2022)
- **Namespace**: `Papers.arxiv_2209_04279`
- **Axioms**: Proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

Adapted (AI-generated Lean 4 formalization) from:
Thomas Waters and Matthew Cherrie, *"The normal map as a vector field"*, `arXiv:2209.04279`,
<https://arxiv.org/abs/2209.04279> (*Balkan Journal of Geometry and its Applications*, 2022).
Original paper copyright © 2022 Thomas Waters and Matthew Cherrie, licensed under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of <https://creativecommons.org/licenses/by/4.0/legalcode>).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.

## Scope and Mathematical Overview

This formalization covers all compiled sections (Sections 1–5) of `arXiv:2209.04279v1`
(`normal_map_vector_field.tex`):

1. **Section 1 (Introduction & Preliminaries)**: Winding index `w^α_p` (`windingIndex`), rotation
   index `r^α` (`rotationIndex`), relative circle degree (`relCircleDegree`), the integral
   curvature formula `2π r^α = ∫ ‖α'‖ κ`, unit-speed arc-length reparametrization, and frame/GL⁺
   invariance of relative circle degree.
2. **Section 2 (Finite Critical Points — Theorem 1 & Corollary)**: The planar normal map
   `F_p(s, ρ) = α(s) + ρ n(s) - p` (`planarNormalMap`), its Jacobian determinant
   `det DF_p(s, ρ) = ‖α'(s)‖ (1 - ρ κ(s))` (Equation (1)), identification of critical points with
   stationary points of `D²_p(s) = ‖α(s) - p‖²`, Theorem 1 (`theorem_one_finite_critical_points`:
   centres `ρ* < 1/κ(s*)` have index `+1`, saddles `ρ* > 1/κ(s*)` have index `-1`, equal counts
   `≥ 1`, total index `0`), the second-order Taylor jet of the perturbed normal map
   (`normalMap_perturbation_quadratic_jet`), the unlabelled Corollary
   (`corollary_normal_segments_to_curve`: `2 n_p` normal segments, half crossing the evolute),
   and a concrete non-circle ellipse witness (`0 < b < a`, `2` centres, `2` saddles, `N₀ = 4`).
3. **Section 3 (Global Perspective on the Sphere — Lemma 1, Theorems 2–4 & Matrix Summary)**:
   Central projection from the cylinder `[0, L) × ℝ` to `S²` and equatorial stereographic-style
   charts (`cylinderToPlane`, `cylinderToPlaneSouth`), Lemma 1 (`lemma_one_relCircleDegree_add`,
   `lemma_one_relCircleDegree_proj`, `lemma_one_relCircleDegree_proj_south`), Theorem 2
   (`theorem_two_pole_indices`: `i_N = 1 + r^α` and `i_S = 1 - r^α`, Equation (2)), Theorem 4
   (`theorem_four_curve_winding`: `w^α_p = r^α - m_p`, Equation (5)), Theorem 3
   (`theorem_three_evolute_winding`: `w^β_p = r^α - n_p`, Equation (3)), the total-normals
   identity `2 w^β_p = 2 r^α - N_p` (Equation (4)), the evolute tangent formula
   `β'(s) = (-κ'(s)/κ(s)²) n(s)` and vertex/cusp equivalence (`deriv_planarEvolute_eq_zero_iff`),
   the `4 × 4` linear system (`section_three_matrix_identity`, taking the external cusp relation
   `2 r^β = ν + 2 r^α` from Waters [21] as an explicit hypothesis as in the paper), and a
   concrete ellipse witness.
4. **Section 4 (Higher Dimensions — Surfaces in `ℝ³`)**: The 3D normal map
   `F_p(u, v, ρ) = r(u, v) + ρ n(u, v) - p` (`surfaceNormalMap`), principal-frame Jacobian
   `det DF_p = (1 - ρ κ₁)(1 - ρ κ₂)` and Poincaré index formula
   `ind(F_p, q*) = sign((1 - ρ* κ₁)(1 - ρ* κ₂))` (`vectorFieldIndex_surfaceNormalMap_principal`,
   Equation (6)), second derivative of `D²_p` along principal directions
   (`secondDeriv_surfaceDistSq_principal`), concrete `S²` distance-squared `D²_p` Morse sum
   (`morse_surfaceDistSqSphere_index_sum`: `n⁺_p + n⁻_p - n⁰_p = 2`, `1 ≤ n⁺_p`, `1 ≤ n⁻_p`,
   adapted gradient-like index sum `2`), explicit `S³` two-point compactification
   `compactifiedSurfaceNormalMap` with individual pole indices `i_N = -1` and `i_S = -1`
   (`vectorFieldIndex_compactifiedSurfaceNormalMap_northPole`,
   `vectorFieldIndex_compactifiedSurfaceNormalMap_southPole`,
   `compactifiedSurfaceNormalMap_finite_index_sum`), conditional algebraic focal-sheet winding
   relations (`surface_focal_winding_relations` and `surface_total_normals_eq`:
   `N_p = 2(1 + w^{β₁}_p + w^{β₂}_p)`), a triaxial ellipsoid witness (`0 < c < b < a`) computing
   axial critical points, 3D Poincaré indices, and non-umbilic saddle second derivatives
   (`ellipsoid_saddle_secondDeriv_witness`), and an unconditional unit-sphere witness
   (`unitSphere_compactified_witness`).
5. **Section 5 (Concluding Remarks — Signed Curvature)**: Extension of Theorem 1
   (`signed_curvature_finite_critical_points`), saddle/centre regions (`1 - ρ κ(s) ≶ 0`), and
   Theorem 4 (`signed_curvature_winding_index`: `w^α_p = r^α - (m⁺_p - m⁻_p)`) to curves whose
   signed curvature `κ(s)` changes sign.

## Formalization Notes

- **Section 4 focal-sheet winding relations (`surface_focal_winding_relations`,
  `surface_total_normals_eq`)**: The source manuscript (`arXiv:2209.04279v1`, Section 4) does not
  formally define focal-surface winding indices `w^{β₁}_p`, `w^{β₂}_p` in `ℝ³`, argues the
  `d = 1` relations `w^{β₁}_p = n⁺_p - 1`, `w^{β₂}_p = n⁻_p - 1` via a heuristic bifurcation
  discussion, and explicitly states the degree-`d` extension `w^{β₁}_p = n⁺_p - d`,
  `w^{β₂}_p = n⁻_p - d` (and general-degree pole indices `-d`) as a conjecture left to future
  work. Accordingly, `surface_focal_winding_relations` and `surface_total_normals_eq` formalize the
  exact algebraic consistency identity `N_p = 2(w^{β₁}_p + w^{β₂}_p) + 2d` with those focal-sheet
  winding relations taken as explicit hypotheses.
- **Section 4 `S²`/`S³` global results and principal-direction helper**:
  `sum_vectorFieldIndex_sphereTwo_eq_two`, `sum_vectorFieldIndex_sphereThree_eq_zero`,
  `surface_morse_index_sum`, and `surface_pole_index_sum` state the Euler-characteristic index
  identities (`χ(S²) = 2`, `χ(S³) = 0`) abstractly, while `SurfaceDistSqMorse.lean` and
  `SurfaceCompactification.lean` construct the concrete `D²_p` Morse function on `S²` and the
  explicit `S³` compactification `compactifiedSurfaceNormalMap` proving `i_N = -1` and `i_S = -1`
  individually. In `SurfaceNormalMap.lean`, `secondDeriv_surfaceDistSq_principal` takes only the
  directional derivative along `w` (`HasDerivAt (fun t ↦ n (uv + t • w)) ((-k) • e) 0`) so it
  applies at non-umbilic saddles (`ellipsoid_saddle_secondDeriv_witness`) as well as umbilic
  points.

## Section-to-Module Mapping

| Source Section | Lean Module | Key Declarations |
|---|---|---|
| Section 1 | `Papers/arxiv_2209_04279/Preliminaries.lean` | `windingIndex`, `rotationIndex`, `relCircleDegree`, `rotationIndex_eq_integral_curvature`, `exists_unitSpeed_reparam` |
| Section 2–3 (tools) | `Papers/arxiv_2209_04279/PlanarIndexAndMorse.lean` | `planarPoincareIndex`, `planarPoincareIndexR2`, `starDegree_eq_sum_planarPoincareIndex`, `ballDegree_eq_sum_planarPoincareIndex`, `finite_periodicCritSet_and_counts` |
| Section 2 & Section 5 | `Papers/arxiv_2209_04279/FiniteCriticalPoints.lean` | `planarNormalMap`, `det_planarNormalMapFDeriv`, `theorem_one_finite_critical_points`, `normalMap_perturbation_quadratic_jet`, `signed_curvature_finite_critical_points`, `corollary_normal_segments_to_curve`, `ellipse_origin_critical_counts` |
| Section 3.1–3.2 | `Papers/arxiv_2209_04279/CylinderProjection.lean` | `cylinderToSphere`, `cylinderToPlane`, `cylinderToPlaneSouth`, `lemma_one_relCircleDegree_add`, `lemma_one_relCircleDegree_proj`, `lemma_one_relCircleDegree_proj_south` |
| Section 3.2–3.3 | `Papers/arxiv_2209_04279/ProjectedVectorFields.lean` | `northProjectedField`, `southProjectedField`, `planarPoincareIndexR2_northProjectedField_of_crit`, `planarPoincareIndexR2_southProjectedField_of_crit` |
| Section 3.3 | `Papers/arxiv_2209_04279/PoleIndices.lean` | `theorem_two_pole_indices` |
| Section 3.4 & Section 5 | `Papers/arxiv_2209_04279/CurveWindingAndNormals.lean` | `isNormalSegment`, `negNormalSegmentSet`, `signed_curvature_winding_index`, `theorem_four_curve_winding` |
| Section 3.5–3.6 | `Papers/arxiv_2209_04279/EvoluteWindingAndCusps.lean` | `theorem_three_evolute_winding`, `total_normals_evolute_winding`, `deriv_planarEvolute_of_norm_deriv_eq_one`, `deriv_planarEvolute_eq_zero_iff`, `section_three_matrix_identity`, `ellipse_origin_winding_and_counts` |
| Section 4 | `Papers/arxiv_2209_04279/SurfaceNormalMap.lean` | `surfaceNormalMap`, `vectorFieldIndex_surfaceNormalMap_principal`, `secondDeriv_surfaceDistSq_principal`, `sum_vectorFieldIndex_sphereTwo_eq_two`, `sum_vectorFieldIndex_sphereThree_eq_zero`, `surface_total_normals_eq`, `ellipsoid_axial_critical_signs`, `ellipsoid_saddle_secondDeriv_witness` |
| Section 4 (`S²` Morse) | `Papers/arxiv_2209_04279/SurfaceDistSqMorse.lean` | `surfaceDistSqSphere`, `criticalPoint_surfaceDistSqSphere_iff_normal`, `morse_surfaceDistSqSphere_index_sum` |
| Section 4 (`S³` compactification) | `Papers/arxiv_2209_04279/SurfaceCompactification.lean` | `sphereTwoProdRealToSphereThree`, `compactifiedSurfaceNormalMap`, `compactifiedSurfaceNormalMap_eq_zero_iff_normal`, `vectorFieldIndex_compactifiedSurfaceNormalMap_northPole`, `vectorFieldIndex_compactifiedSurfaceNormalMap_southPole`, `compactifiedSurfaceNormalMap_finite_index_sum` |
| Section 4 (witness) | `Papers/arxiv_2209_04279/SurfaceSphereWitness.lean` | `unitSphere_compactified_witness` |
