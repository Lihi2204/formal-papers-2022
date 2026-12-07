# Formalization of arXiv:2212.11070v1

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Sergiy V. Borodachov, *Pointwise optimal multivariate spline method for recovery of twice differentiable functions on a simplex* (`arXiv:2212.11070v1`).

## Source & Attribution

- **Title**: *Pointwise optimal multivariate spline method for recovery of twice differentiable functions on a simplex*
- **Author(s)**: Sergiy V. Borodachov
- **Copyright**: Copyright © 2022 Sergiy Borodachov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.11070 (`arXiv:2212.11070v1`); arXiv math.NA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Canonical Carriers

All definitions, auxiliary lemmas, propositions, theorems, corollaries, and remarks compiled in `main.tex` (`arXiv:2212.11070v1`) are formalized and proved in `namespace Papers.arxiv_2212_11070` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All results are stated on canonical `Mathlib` and `PaperLib` carriers:
- Ambient space: `EuclideanSpace ℝ (Fin d)`
- Non-degenerate simplex: `Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d` (with `.circumcenter`, `.circumradius`, `.face`, `.closedInterior`)
- Barycentric coordinates: `AffineBasis.coord`
- Metric projection onto a closed convex set: `convexProjection` (`PaperLib.Analysis.FixedPoint.BaillonBruckReich`)
- Voronoi cells: `Metric.voronoiCell` (`PaperLib.Probability.StochasticGeometry.VoronoiTessellation`)
- Differentiability and gradients: `ContDiff`, `ContDiffOn`, `HasGradientAt`, `gradient`, `gradientWithin`
- Monotone seminorms on continuous functions: `Seminorm ℝ C(P, ℝ)`
- Worst-case pointwise and global recovery errors: `ENNReal` (`ℝ≥0∞`) suprema/infima to handle possibly unbounded recovery algorithms without real-valued `sSup`/`sInf` totalization artifacts.

## Module Map

- `Papers/arxiv_2212_11070.lean`: Umbrella export re-exporting all paper modules.
- `Papers/arxiv_2212_11070/Defs.lean`: Core geometric objects (`SimplexD`, `simplexSet`, `halfSimplex`, `baryCoord`, `halfBaryCoord`, `openFaceT`, `openFaceU`, `faceAffineSpan`, `equidistantSet`, `faceCircumcenter`, `faceCircumradius`, `IsCompletelyWellCentered`, `projU`, `IsAdmissibleDomain`), function classes (`W1Infty`, `W2Infty`, `W1Class`, `W2Class`), recovery problem definitions (`infoVec`, `pointwiseError`, `optPointwiseError`, `IsPointwiseOptimalAlg`, `IsMonotoneSeminorm`, `globalError`, `optGlobalError`, `IsGlobalOptimalAlg`, `IsPointwiseOptimalGlobalAlg`), optimal spline operator (`optimalSplineOfInfo`, `optimalSpline`, `optimalPointwiseAlg`), error function (`errorFn`), and Voronoi/well-centered partition cells (`AreMutuallyOrthogonal`, `voronoiCellV`, `voronoiFace`, `voronoiFaceInterior`, `wellCenteredCell`).
- `Papers/arxiv_2212_11070/Auxiliary.lean`: Section 6 (`lemma_distconv`, `lemma_phiLip`, `prop_W2`) and shared geometric/continuity API (including `optimalGlobalAlg` and `isAdmissibleDomain_univ`).
- `Papers/arxiv_2212_11070/ErrorFunction.lean`: Section 8 / Theorem `Th2` (`hasGradientAt_errorFn`, `gradient_errorFn`, `contDiff_errorFn`, `gradient_errorFn_lipschitz`, `errorFn_mem_W2Class_univ`, `errorFn_vertex`, `gradient_errorFn_vertex`, `infoVec_errorFn`, `thm_errorFn_properties`).
- `Papers/arxiv_2212_11070/OptimalRecovery.lean`: Section 9 / Theorem `Th1` (`abs_sub_linear_le_of_mem_W2Infty`, `abs_sub_optimalSpline_le_errorFn`, `errorFn_nonneg`, `optPointwiseError_W2Class`, `isPointwiseOptimalAlg_optimalPointwiseAlg`, `isPointwiseOptimalGlobalAlg_optimalGlobalAlg`, `optGlobalError_W2Class`, `isGlobalOptimalAlg_optimalGlobalAlg`, `thm_optimalRecovery`) and Corollary `q1'` (`cor_zero_info_sup`, `cor_zero_info_sup_ennreal`).
- `Papers/arxiv_2212_11070/WellCentered.lean`: Section 7 (`lemma_T_J`, `cor_dot_p`, `lemma_conv_phi`, `lemma_phi_J`, `lemma_subset`, `thm_set`), Theorem `well_c` (`thm_well_c`), and Proposition `T_c` (`prop_T_c`).
- `Papers/arxiv_2212_11070/Partition.lean`: Appendix Lemma `L10a` (`equidistantSubspace`, `coe_equidistantSubspace`, `lemma_L10a`), Appendix Lemma `L10` (`lemma_L10`), `nonempty_voronoiFaceInterior`, and Proposition `partition` (`prop_partition`).
- `Papers/arxiv_2212_11070/ErrorAnalysis.lean`: Section 5 & Section 10 — Theorem `E` (`thm_errorFn_on_cell`), special-case Remarks (`errorFn_on_halfSimplexSet`, `errorFn_on_vertex_cell`), Lemma `phi_x` (`lemma_phi_x`), and Theorem `nd` (`thm_normal_deriv_zero`, with orthogonal-projection equivalence `mem_closedInterior_face_starProjection_iff`).
- `Papers/arxiv_2212_11070/WellCenteredRecovery.lean`: Corollary `wcT` (`cor_wcT`) and joint non-vacuity verification on a concrete regular tetrahedron in `ℝ^3` (`regTetrahedron`, `regTetrahedron_isCompletelyWellCentered`, `regTetrahedron_facet_proj`, `evalSeminorm`, `regTetrahedron_joint_nonvacuity`).

## Paper-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2212_11070.*`) |
|---|---|
| Problem `P1` (`L90-98`) | `pointwiseError`, `optPointwiseError`, `IsPointwiseOptimalAlg` |
| Problem `P2` (`L110-118`) | `IsMonotoneSeminorm`, `globalError`, `optGlobalError`, `IsGlobalOptimalAlg` |
| Definition of pointwise optimal global algorithm (`L120-124`) | `IsPointwiseOptimalGlobalAlg` |
| Definition of `W^r(P)` (`L129-133`) | `W1Infty`, `W2Infty`, `W1Class`, `W2Class` |
| Definition `D3.1` (admissible domain, `L229-234`) | `IsAdmissibleDomain` |
| Definition `cwc` (completely well-centered, `L272-275`) | `IsCompletelyWellCentered` |
| Proposition `T_c` (`L279-281`) | `prop_T_c` |
| Theorem `Th1` (`L299-312`) | `thm_optimalRecovery` |
| Corollary `wcT` (`L323-325`) | `cor_wcT` |
| Theorem `Th2` (`L333-343`) | `thm_errorFn_properties` |
| Corollary `q1'` & Remark `j1'` (`L356-361`, `L1001-1007`) | `cor_zero_info_sup`, `cor_zero_info_sup_ennreal` |
| Proposition `partition` (`L396-401`) | `prop_partition` |
| Theorem `well_c` (`L409-414`) | `thm_well_c` |
| Theorem `E` (`L424-433`) | `thm_errorFn_on_cell` |
| Special-case Remarks (`L439`) | `errorFn_on_halfSimplexSet`, `errorFn_on_vertex_cell` |
| Theorem `nd` (`L442-445`) | `thm_normal_deriv_zero` |
| Lemma `distconv` (`L455-461`) | `lemma_distconv`, `lemma_distconv_closed` |
| Lemma `phiLip` (`L463-465`) | `lemma_phiLip` |
| Proposition `W2` (`L491-494`) | `prop_W2`, `prop_W2_univ` |
| Lemma `T_J` (`L558-564`) | `lemma_T_J` |
| Corollary `dot_p` (`L606-611`) | `cor_dot_p` |
| Lemma `conv_phi` (`L646-648`) | `lemma_conv_phi` |
| Lemma `phi_J` (`L662-664`) | `lemma_phi_J` |
| Lemma `subset` (`L687-689`) | `lemma_subset` |
| Theorem `set` (`L703-705`) | `thm_set` |
| Lemma `phi_x` (`L1175-1177`) | `lemma_phi_x` |
| Lemma `L10a` (`L1243-1246`) | `lemma_L10a` |
| Lemma `L10` (`L1261-1264`) | `lemma_L10` |
