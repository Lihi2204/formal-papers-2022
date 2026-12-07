# Solution of Linear Systems of Equations Ax=b and Ax=0 using Unifying Approach with Geometric Algebra: Outer Product Application and Angular Conditionality

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Vaclav Skala, *Solution of Linear Systems of Equations Ax=b and Ax=0 using Unifying Approach with Geometric Algebra: Outer Product Application and Angular Conditionality*, `arXiv:2212.12297v1` (`Unifying-Approach.tex`).

### 1. Determinant Exponent in the $n$-Dimensional Outer-Product Transformation Law (Section 6, Eq. (22))

- **Source location**: `Unifying-Approach.tex`, Section "New Geometric Transformation", Equation (22).
- **Source statement**: For $n$ vectors $\mathbf{a}_1, \dots, \mathbf{a}_n$ in the $(n + 1)$-dimensional homogeneous coordinate space and a linear transformation $\mathbf{M}$, Eq. (22) writes
  $$(\mathbf{M}\mathbf{a}_1) \wedge (\mathbf{M}\mathbf{a}_2) \wedge \ldots \wedge (\mathbf{M}\mathbf{a}_n) = \det(\mathbf{M})^{n-1} (\mathbf{M}^{-1})^T (\mathbf{a}_1 \wedge \mathbf{a}_2 \wedge \ldots \wedge \mathbf{a}_n).$$
- **Note**: The exponent on $\det(\mathbf{M})$ is $1$, not $n - 1$. In the $E^3$ case ($n = 2$ vectors in $\mathbb{R}^3$, Eq. (20)), $n - 1 = 1$, so the two expressions coincide. For every $n \ne 2$, $\det(\mathbf{M})^{n-1}$ disagrees with the true multilinear determinant covariance factor $\det(\mathbf{M})$.
- **Counterexample (`errata_crossProduct_En_counterexample`)**: Take $n = 3$ in $\mathbb{R}^4$ with $\mathbf{M} = 2 I_4$ ($\det(\mathbf{M}) = 16$) and the standard basis vectors $\mathbf{a}_1 = \mathbf{e}_0$, $\mathbf{a}_2 = \mathbf{e}_1$, $\mathbf{a}_3 = \mathbf{e}_2$. By multilinearity, $(\mathbf{M}\mathbf{a}_1) \wedge (\mathbf{M}\mathbf{a}_2) \wedge (\mathbf{M}\mathbf{a}_3) = 8 (\mathbf{a}_1 \wedge \mathbf{a}_2 \wedge \mathbf{a}_3) = (0, 0, 0, -8)$, whereas $\det(\mathbf{M})^{3-1} (\mathbf{M}^{-1})^T (\mathbf{a}_1 \wedge \mathbf{a}_2 \wedge \mathbf{a}_3) = 16^2 \cdot \frac{1}{2} (0, 0, 0, -1) = (0, 0, 0, -128)$.
- **Formalized repair (`extCross_map_mulVec_inv`)**: For every invertible $(n + 1) \times (n + 1)$ matrix $\mathbf{M}$ over a field $K$ and every $\mathbf{D} \in K^{n \times (n + 1)}$,
  $$\mathrm{extCross}(\mathbf{M}\mathbf{D}^T) = \det(\mathbf{M}) (\mathbf{M}^{-1})^T \mathrm{extCross}(\mathbf{D}).$$

## Source & Attribution

- **Title**: *Solution of Linear Systems of Equations Ax=b and Ax=0 using Unifying Approach with Geometric Algebra: Outer Product Application and Angular Conditionality*
- **Author(s)**: Vaclav Skala
- **Copyright**: Copyright © 2022 Vaclav Skala (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.12297 (`arXiv:2212.12297v1`); arXiv math.GM (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers the mathematical definitions, algebraic identities, projective geometric constructions, and angular conditionality theory of `arXiv:2212.12297v1` in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Projective coordinates and Euclidean geometric algebra** (`Papers.arxiv_2212_12297.GeometricProduct`):
   - Homogeneous coordinates `[x₁, …, xₙ : x_w]` and conversions `euclidToHomog`, `homogToEuclid`, and `homogToProj` into `Projectivization K (Fin (n + 1) → K)` (Section 2, Eqs. (1)–(2)).
   - Euclidean Clifford algebra `euclideanClifford R n` for the standard sum-of-squares quadratic form `euclideanQuadForm R n`, proving $\mathbf{a}\mathbf{b} = \mathbf{a}\cdot\mathbf{b} + \mathbf{a}\wedge\mathbf{b}$ (`geomProd_eq_inner_add_wedge`), vector inverse $\mathbf{a}^{-1} = \mathbf{a} / \|\mathbf{a}\|^2$ (`gaVec_mul_gaVecInv`), orthonormal basis relations (`gaBasis_mul_self`, `gaBasis_anticomm`), the $E^3$ pseudoscalar and cross-product bridge (`gaWedge3_eq_crossProduct_mul_pseudoscalar`), and the projective skew-symmetric tensor product decomposition (`skewTensorProj`, Section 3, Eqs. (3)–(17)).
2. **Projective duality and unified linear system solution** (`Papers.arxiv_2212_12297.OuterProductLinearSystems`):
   - Projective point–hyperplane incidence `projIncident` and duality symmetry `projIncident_comm` (Section 4).
   - Generalized $n$-ary outer product `extCross` in $R^{n+1}$, its alternating multilinear structure `extCrossAlternating`, orthogonality $\mathbf{D}\boldsymbol{\xi} = \mathbf{0}$ (`mulVec_extCross_eq_zero`), full-rank kernel characterization (`mulVec_eq_zero_iff_exists_smul_extCross`), unified outer-product solver for $\mathbf{A}\mathbf{x} = \mathbf{b}$ via $[\mathbf{A} \mid -\mathbf{b}]$ in both regular (`augNegMatrix_extCross_solves`) and singular/ideal-point (`augNegMatrix_extCross_singular_direction`) cases (Section 5, Eqs. (18)–(19)), and agreement with the 4D cross-product formula `cross4D` (Appendix).
3. **Geometric transformations, barycentric coordinates, and Plücker coordinates** (`Papers.arxiv_2212_12297.TransformationsAndGeometry`):
   - Matrix covariance of the 3D cross product (`crossProduct_map_mulVec_inv`, `crossProduct_specialOrthogonal`) and the $n$-ary outer product (`extCross_map_mulVec_inv`, together with a counterexample `errata_crossProduct_En_counterexample` to Eq. (22)'s $\det(\mathbf{M})^{n-1}$ exponent; see `## Formalization Notes`), plus primal and dual tensor product transformations (`vecMulVec_mulVec_entry_primal`, `vecMulVec_mulVec_entry_dual`, Section 6, Eqs. (20)–(26)).
   - 2D line intersection and point join (`line2D_intersection_euclid`, `line2D_join_incident`), 3D 3-plane intersection and 3-point plane join (`plane3D_intersection_euclid`, `plane3D_join_incident`), outer-product homogeneous barycentric coordinates (`barycentricOuter_reproduces`), and Plücker coordinates with parametric 3D line reconstruction (`plucker_grassmann_orth`, `pluckerLineParam_passes_through`, Section 7, Eqs. (27)–(36)).
4. **Angular conditionality** (`Papers.arxiv_2212_12297.AngularConditionality`):
   - Pairwise acute row angle `rowAcuteAngle` (bridged to `InnerProductGeometry.angle` via `acuteAngle_eq_min_angle`) and angular conditionality number `angularCond` $\kappa_{\mathrm{ang}}(\mathbf{M}) \in [0, 1]$ (`angularCond_nonneg`, `angularCond_le_one`), singularity criterion (`det_eq_zero_of_angularCond_eq_zero`), row-scaling invariance (`angularCond_diagonal_mul`), column-scaling sensitivity (`exists_angularCond_mul_diagonal_ne`), the diagonal scaling example (`diagonal_example_angularCond_eq_one`), and a joint consistency theorem (`intended_domain_joint_consistency`, Section 7.1, Eqs. (37)–(38)).

## Module Map

- `Papers/arxiv-2212.12297.lean` — Root umbrella importing all four submodules.
- `Papers/arxiv-2212.12297/GeometricProduct.lean` — Sections 2–3: homogeneous coordinates, Euclidean Clifford geometric algebra, and tensor product block decomposition.
- `Papers/arxiv-2212.12297/OuterProductLinearSystems.lean` — Sections 4–5 & Appendix: projective duality, generalized $n$-ary outer product `extCross`, unified $\mathbf{A}\mathbf{x} = \mathbf{b}$ / $\mathbf{A}\mathbf{x} = \mathbf{0}$ solver, and 4D cross product.
- `Papers/arxiv-2212.12297/TransformationsAndGeometry.lean` — Sections 6–7: linear transformation laws, 2D/3D projective intersections and joins, barycentric coordinates, and Plücker coordinates.
- `Papers/arxiv-2212.12297/AngularConditionality.lean` — Section 7.1: angular conditionality criterion, row-scaling invariance, and examples.
- `## Formalization Notes` — Statement discrepancy notes for `arXiv:2212.12297v1`.
