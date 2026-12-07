# Optimal Antipodal Configuration of $2d$ Points on a Sphere in $\mathbb R^d$ for Covering

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Sergiy Borodachov,
*Optimal Antipodal Configuration of $2d$ Points on a Sphere in $\mathbb R^d$ for Covering*
(`arXiv:2210.12472v1`).

All definitions, lemmas, propositions, theorems, corollaries, and proofs in the compiled source
(`main.tex`) are formalized in `namespace Papers.arxiv_2210_12472`
and verified solely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Optimal Antipodal Configuration of $2d$ Points on a Sphere in $\mathbb R^d$ for Covering*
- **Author(s)**: Sergiy Borodachov
- **Copyright**: Copyright © 2022 Sergiy Borodachov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.12472 (`arXiv:2210.12472`, version `arXiv:2210.12472v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers/arxiv-2210.12472.lean` — Top-level entry module re-exporting all submodules.
- `Papers/arxiv-2210.12472/Defs.lean` — Canonical definitions on `EuclideanSpace ℝ (Fin d)`,
  `Metric.sphere 0 1`, `Affine.Simplex`, and `EReal`: mesh norm (`meshNorm`), Problem 1.1
  (`optimalCoveringRadius`, `IsOptimalCovering`), dot-product covering (`dotCovering`,
  `IsMaxDotCovering`), Remark 2.1 (`remark_covering_iff_dotCovering`), antipodal configurations
  (`IsAntipodal`), general position (`InGeneralPosition`), regular cross-polytopes
  (`IsRegularCrossPolytope`, `stdCrossPolytope`), centered configurations (`IsCentered`),
  Problem 3.1 potentials and polarization (`IsPotentialFun`, `IsDotPotentialFun`,
  `distPolarization`, `configPolarization`, `optimalDistPolarization`, `optimalDotPolarization`),
  radial projection (`radialProj`, `radialProjImage`), truncated cones (`coneHull`, `coneBall`),
  and regular simplices (`IsRegularSimplex`).
- `Papers/arxiv-2210.12472/CrossPolytopePolytope.lean` — Distinctness of antipodal points in
  general position (`injective_of_isAntipodal_inGeneralPosition`), Lemma 4.2 (
  `lemma_q_antipodal_facets`, `lemma_q_facets_with_normals`), radial partition of $S^{d-1}$,
  standard cross-polytope covering value (`dotCovering_stdCrossPolytope`,
  `dotCovering_of_isRegularCrossPolytope`), facet spherical measure
  $2^{-d}\,\mathrm{Vol}_{d-1}(S^{d-1})$ (`toSphere_radialProjImage_stdCrossPolytope_facet`), and
  orthogonality of a regular facet at height $1/\sqrt{d}$
  (`isRegularCrossPolytope_of_regular_facet_height_inv_sqrt`).
- `Papers/arxiv-2210.12472/SphericalSimplexVolume.lean` — Spherical Haar vs. $(d-1)$-dimensional
  Euclidean Hausdorff measure (`euclideanHausdorffMeasure_radialProjImage_eq_toSphere`),
  cone-volume identity (`toSphere_radialProjImage_eq_mul_volume_coneBall`), continuity and
  existence of a volume-maximizing inscribed simplex (`continuousOn_volume_coneBall_convexHull`,
  `exists_maximizer_inscribed_simplex`), regular simplex existence and orthogonal invariance
  (`exists_isRegularSimplex_inscribed`, `toSphere_radialProjImage_eq_of_isRegularSimplex`), strict
  height monotonicity (`toSphere_radialProjImage_strictAnti_height`), and the $d = 2$ case of
  Lemma 4.1 (`isRegularSimplex_of_dim_two`, `toSphere_radialProjImage_eq_of_dim_two`).
- `Papers/arxiv-2210.12472/SteinerMaximizer.lean` — Appendix (Section 7) proof of Lemma 4.1
  using `TauCeti.steinerSymmetrization`, outward vertex perturbation, and radial
  expansion onto $H \cap S^{d-1}$ (`lemma_p_maximizer_iff_isRegularSimplex`,
  `toSphere_radialProjImage_le_of_isRegularSimplex`,
  `toSphere_radialProjImage_lt_of_not_isRegularSimplex`, `lemma_p_coordHyperplane`).
- `Papers/arxiv-2210.12472/CoveringTheorem.lean` — Main Theorem 2.2 (inequality (2):
  `theorem_covering`, `theorem_covering_le`, `theorem_covering_eq_iff`,
  `meshNorm_antipodal_ge`) and Corollary 3.2 (`corollary_centered`).
- `Papers/arxiv-2210.12472/HermitePotential.lean` — Section 5 Theorem 5.1 (
  `theorem_mstiff_min_at_dualCube`, `theorem_mstiff_polarization_eq`) via even Hermite quadratic
  interpolation, Rolle's theorem / MVT, and convexity of $g''$, together with the centered
  polarization bound (`configPolarization_le_of_isCentered`).
- `Papers/arxiv-2210.12472/Polarization.lean` — Section 6 Corollaries 3.3 (inequality (4):
  `corollary_polarization`) and 3.4 (`corollary_uniqueness`),
  distance-squared Problem 3.1 versions (`corollary_polarization_dist`,
  `corollary_uniqueness_dist`), and explicit non-vacuity witness
  (`nonvacuity_polarization_and_covering`).

## Correspondence with Compiled Paper Statements

| Paper Statement (`main.tex`) | Lean 4 Declaration (`Papers.arxiv_2210_12472.*`) |
| --- | --- |
| Problem 1.1 (L71–78) | `meshNorm`, `optimalCoveringRadius`, `IsOptimalCovering` |
| Remark 2.1 (L101–109) | `dotCovering`, `IsMaxDotCovering`, `remark_covering_iff_dotCovering` |
| General-position distinctness (L111) | `injective_of_isAntipodal_inGeneralPosition` |
| Theorem 2.2 ((2), L114–120) | `theorem_covering`, `theorem_covering_le`, `theorem_covering_eq_iff`, `meshNorm_antipodal_ge` |
| Problem 3.1 (L143–149, L165–171) | `IsPotentialFun`, `IsDotPotentialFun`, `distPolarization`, `configPolarization`, `distPolarization_eq_configPolarization`, `optimalDistPolarization_eq_optimalDotPolarization` |
| Corollary 3.2 (L174–176) | `corollary_centered` |
| Corollary 3.3 ((4), L181–186) | `corollary_polarization`, `corollary_polarization_dist` |
| Corollary 3.4 (L188–190) | `corollary_uniqueness`, `corollary_uniqueness_dist` |
| Lemma 4.1 (L214–216 & Section 7 L360–382) | `lemma_p_coordHyperplane`, `lemma_p_maximizer_iff_isRegularSimplex`, `toSphere_radialProjImage_le_of_isRegularSimplex`, `toSphere_radialProjImage_lt_of_not_isRegularSimplex` |
| Lemma 4.2 (L223–239) | `lemma_q_antipodal_facets`, `lemma_q_facets_with_normals` |
| Theorem 5.1 (L295–321) | `theorem_mstiff_min_at_dualCube`, `theorem_mstiff_polarization_eq` |
