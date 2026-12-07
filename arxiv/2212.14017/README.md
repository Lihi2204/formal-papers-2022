# Related Problems in Spherical and Solid Geometry (`arXiv:2212.14017v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Related Problems in Spherical and Solid Geometry*
- **Author(s)**: Michael Q. Rieck
- **Copyright**: Copyright © 2022 Michael Q. Rieck (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.14017 (`arXiv:2212.14017v2`); arXiv math.MG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This development formalizes the mathematical definitions, constructions, intermediate lemmas,
propositions, and corollaries in Michael Q. Rieck, *Related Problems in Spherical and Solid
Geometry*, `arXiv:2212.14017v2` (`Rieck_Spherical_and_Solid_Geometry.tex`),
entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero
custom axioms or `sorry`s.

- **Scope**: Propositions 1, 2, and 3, Lemmas 4 and 5, the Section 4 orthogonal-lines
  characterization, and Corollary 7 (constructing a genuine non-collinear elliptic triangle in
  `ℙ ℝ (EuclideanSpace ℝ (Fin 3))`) hold unconditionally as formalized. For Corollary 6 on a
  nondegenerate tetrahedron `Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3`—and equivalently for
  the strict transverse reading `C ≠ C₁, C₂, C₃` of Question 1 / Proposition 1—the unguarded
  statement admits zero-vertex collapse onto the apex `P₀`; we formalize both concrete
  counterexamples and the sharp repaired theorems under the angle-avoidance condition
  `∠A ∉ {α, π - α} ∧ ∠B ∉ {β, π - β} ∧ ∠C ∉ {γ, π - γ}` (see `## Formalization Notes` below).
  The closing informal remark in Section 4 mentioning Mathematica/C++ experiments and open
  conjectures on the obtuse-triangle and three-ray Perspective 3-Point variants is commentary
  rather than a formal theorem claim.

## Formalization Notes

1. **Zero-Vertex Collapse in Corollary 6 and Strict Transversality in Question 1**
   (`Rieck_Spherical_and_Solid_Geometry.tex:87-95`, `Rieck_Spherical_and_Solid_Geometry.tex:238-242`,
   `arXiv:2212.14017v2`):
   Deducing Corollary 6 (*"A tetrahedron with three prescribed edge lines at one of its vertices
   can have an opposite face that is congruent to any given acute or right triangle"*) directly
   from Proposition 2 places pairwise distinct vertices `A ∈ ℓ₁`, `B ∈ ℓ₂`, `C ∈ ℓ₃`, but does not
   prevent one of `A, B, C` from coinciding with the apex `P₀` (dually on the sphere, the great
   circle `𝒞` can coincide with a side great circle `𝒞_j`). When a target interior angle equals
   an angle between two prescribed edge lines (`α` or `π - α`, `β` or `π - β`, or `γ` or `π - γ`),
   every solution to Question 2 can collapse a vertex onto `P₀`, failing to form a nondegenerate
   tetrahedron (`Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3`) and failing strict transversality
   `𝒞 ≠ 𝒞₁, 𝒞₂, 𝒞₃` (`TransverseSphericalQuestion`).
   - **Disproofs**: `Papers.arxiv_2212_14017.not_affineSimplex_right_triangle_of_orthogonal_lines`
     (on pairwise orthogonal edge lines at `P₀`, no nondegenerate tetrahedron has a right-angled
     opposite face),
     `Papers.arxiv_2212_14017.not_affineSimplex_equilateral_of_cos_three_fourths_half_half`
     (on three linearly independent edge lines with mutual cosines `(3/4, 1/2, 1/2)`, no
     nondegenerate tetrahedron has an equilateral opposite face), and
     `Papers.arxiv_2212_14017.not_transverseSphericalQuestion_equilateral_of_cos_three_fourths_half_half`.
   - **Repairs & Witness**: `Papers.arxiv_2212_14017.exists_line_inscribed_congruent_triangle`
     (unrestricted line-inscribed triangle congruence allowing vertex collapse onto `P₀`),
     `Papers.arxiv_2212_14017.exists_tetrahedron_opposite_face_congruent_of_angle_ne`,
     `Papers.arxiv_2212_14017.exists_tetrahedron_opposite_face_congruent_orthogonal_acute`,
     `Papers.arxiv_2212_14017.transverseSphericalQuestion_of_le_pi_div_two_of_angle_ne`, and
     the regular-corner witness
     `Papers.arxiv_2212_14017.tetrahedron_opposite_face_equilateral_witness`.

2. **Coordinate Display of `C₁` in Section 3**
   (`Rieck_Spherical_and_Solid_Geometry.tex:171`, `arXiv:2212.14017v2`):
   In the coordinate display for `C₁` (obtained by rotating
   `C₀ = (b cos(∠A + γ), b sin(∠A + γ), 0)` about the origin by `θ`), the second coordinate is
   printed as `c sin(∠A + γ + θ)` rather than `b sin(∠A + γ + θ)` (whereas `C'` at line 174
   immediately afterwards prints `b sin(∠A + γ + θ)`).
   - **Disproof & Repair**: `Papers.arxiv_2212_14017.printed_sullivanC1_dist_ne` shows that for
     standard triangle parameters `(a = 1, ∠A = π/3, ∠B = π/6, ∠C = π/2, γ = π/2, θ = 0)` the
     printed point fails `dist C₁ A₁ = b`; `Papers.arxiv_2212_14017.sullivanC1` uses
     `b * Real.sin (angA + γ + θ)` and verifies congruence in
     `Papers.arxiv_2212_14017.sullivan_triangle_A1B1C1`.

3. **Inverse Planar Rigid Motion Formula in Section 3**
   (`Rieck_Spherical_and_Solid_Geometry.tex:205`, `arXiv:2212.14017v2`):
   For `T_θ(x, y) = (x cos θ - y sin θ + s₀, x sin θ + y cos θ)` with `s₀ = c csc γ sin θ`
   (line 161), the parenthetical formula for `T_θ⁻¹(x, y)` at line 205 includes an extra trailing
   `+ c csc γ sin θ` in its first coordinate. Because `T_θ` rotates by `θ` first and translates
   by `s₀` second, the exact inverse first coordinate is `(x - s₀) cos θ + y sin θ`.
   - **Disproof & Repair**: `Papers.arxiv_2212_14017.printed_sullivanRigidMotionInv_not_mem_oabCircle0`
     shows that at `(a = 1, ∠A = ∠B = ∠C = π/3, γ = π/2, θ = π/2)`, the printed formula applied
     to `(0, 0, 0)` neither inverts `T_θ` nor lies on `oabCircle`;
     `Papers.arxiv_2212_14017.sullivanRigidMotionInv` uses the exact two-sided inverse and proves
     `Papers.arxiv_2212_14017.sullivanRigidMotionInv_apply_sullivanRigidMotion`,
     `Papers.arxiv_2212_14017.sullivanRigidMotion_apply_sullivanRigidMotionInv`, and
     `Papers.arxiv_2212_14017.sullivanRigidMotionInv_zero_mem_oabCircle0`.

## Module Map

- **`Papers/arxiv_2212_14017.lean`**: Top-level module re-exporting all submodules below.
- **`Papers/arxiv_2212_14017/SphericalSolid.lean`**: Sections 1–2 spherical side constraints
  (`lt_pi_of_spherical_side_bounds`, `gram_det_pos_of_spherical_side_bounds`,
  `linearIndependent_of_spherical_side_bounds`), vertex realization and `O(3)` congruence
  (`exists_spherical_triangle_vertices`, `exists_linearIsometryEquiv_of_spherical_sides`),
  great-circle and solid-triangle formulations of Questions 1 and 2
  (`SphericalGreatCircleQuestion`, `TransverseSphericalQuestion`, `SolidTriangleQuestion`,
  `SolidNonzeroTriangleQuestion`), and **Proposition 3**
  (`sphericalGreatCircleQuestion_iff_solidTriangleQuestion`,
  `transverseSphericalQuestion_iff_solidNonzeroTriangleQuestion`, and spherical-side invariance).
- **`Papers/arxiv_2212_14017/Sullivan.lean`**: Section 3 planar and 3D-rotated points of Sullivan's
  construction (`sullivanA0..sullivanC_hat`), orthogonal-projection and reflection properties of `F`
  and `C''` (`sullivanF_orth_projection_and_reflection`), congruence of all five triangles
  (`sullivan_triangle_A0B0C0..sullivan_triangle_ABC_hat`), exhaustive parameterization
  (`sullivan_exhaustive_parameterization`), the circle `OAB` (`oabCircle`), planar rigid motion
  `sullivanRigidMotion` and its inverse `sullivanRigidMotionInv`, and the Inscribed Angle Theorem
  (`oabCircle_inscribed_angle`).
- **`Papers/arxiv_2212_14017/SullivanLemmas.lean`**: Section 3 **Lemma 4**
  (`sullivan_lemma4_i_iff_ii`, `sullivan_lemma4_iii_iff_iv`, `sullivan_lemma4_iii_imp_ii`),
  **Lemma 5** (`sullivan_lemma5`, `sullivan_lemma5_spherical`), and the coordinate-frame proof of
  Proposition 2 (`solidTriangleQuestion_sullivan_of_le_pi_div_two`).
- **`Papers/arxiv_2212_14017/Propositions.lean`**: Coordinate-free **Proposition 2**
  (`solidTriangleQuestion_of_le_pi_div_two`, `solidTriangleQuestion_of_finrank_one`),
  **Proposition 1** (`sphericalGreatCircleQuestion_of_le_pi_div_two`), and the Section 4
  orthogonal-lines characterization (`acute_or_right_of_orthogonal_lines`,
  `solidTriangleQuestion_orthogonal_lines`).
- **`Papers/arxiv_2212_14017/EllipticPlane.lean`**: Section 4 antipodal unit-sphere quotient and
  `1`-dimensional subspace models of the elliptic plane `ℙ ℝ (EuclideanSpace ℝ (Fin 3))` equipped
  with `Projectivization.angularDist` (`sphereToElliptic`, `ellipticLineSubmodule`,
  `ellipticSubspaceEquiv`, `dist_sphereToElliptic`), collinearity (`EllipticCollinear`), and
  unconditional **Corollary 7** (`exists_elliptic_triangle`,
  `exists_elliptic_triangle_equilateral_unconditional`).
- **`Papers/arxiv_2212_14017/Tetrahedron.lean`**: Section 4 **Corollary 6** zero-vertex collapse
  counterexamples on `Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3`
  (`not_affineSimplex_right_triangle_of_orthogonal_lines`,
  `not_affineSimplex_equilateral_of_cos_three_fourths_half_half`,
  `not_transverseSphericalQuestion_equilateral_of_cos_three_fourths_half_half`), sharp angle-avoidance
  characterizations (`solidNonzeroTriangleQuestion_of_le_pi_div_two_of_angle_ne`,
  `transverseSphericalQuestion_of_le_pi_div_two_of_angle_ne`), unrestricted line-inscribed triangle
  congruence (`exists_line_inscribed_congruent_triangle`), repaired tetrahedron existence
  (`exists_tetrahedron_opposite_face_congruent_of_angle_ne`,
  `exists_tetrahedron_opposite_face_congruent_orthogonal_acute`), and a regular-corner witness
  (`tetrahedron_opposite_face_equilateral_witness`).
- **`PaperLib/LinearAlgebra/Projectivization/AngularMetric.lean`**: Reusable projective
  inner-product overlap `Projectivization.innerOverlap` and elliptic / Fubini–Study angular metric
  `Projectivization.angularDist` and `Projectivization.Elliptic.instMetricSpace` on `ℙ K V`.

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2212_14017'
```
