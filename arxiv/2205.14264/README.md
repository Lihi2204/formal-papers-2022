# The Analysis of Optimization Algorithms: A Dissipativity Approach

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Laurent Lessard, *"The Analysis of Optimization Algorithms, A Dissipativity Approach"* (`arXiv:2205.14264v1`).

## Source & Attribution

- **Title**: *The Analysis of Optimization Algorithms, A Dissipativity Approach*
- **Author(s)**: Laurent Lessard
- **Copyright**: Copyright © 2022 Laurent Lessard (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.14264 (`arXiv:2205.14264v1`); DOI: https://doi.org/10.1109/MCS.2022.3157115; in IEEE Control Systems Magazine, vol. 42, no. 3, pp. 58-72, June 2022
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, lemmas, theorems, case-study semidefinite programming (SDP) certificates, and analytical convergence-rate bounds in `arXiv:2205.14264v1` are formalized inside `namespace Papers.arxiv_2205_14264` over arbitrary real inner product and Hilbert spaces `H` (generalizing $\mathbb{R}^d$), and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Numerical bisection plots from the preprint (Figures 5–7) are represented via their exact underlying SDP feasibility conditions and closed-form analytical solutions.

## Section-to-Module Mapping

| Paper Section | Paper Equations / Theorems / Figures | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Sec. 1 (Black-box paradigm) | Eqs. (1)–(3) | `Dissipativity.lean`, `GradientDescent.lean` | `HasGeometricRate`, `worstCaseGeomRate`, `hasGeometricRate_of_gt_worstCaseGeomRate`, `pgdIterates` |
| Sec. 2 (Algorithm analysis as robust control) | Eqs. (4)–(7), Figs. 1–3 | `Dissipativity.lean`, `GradientDescent.lean`, `NesterovAccelerated.lean`, `ADMM.lean` | `LTIFeedbackSystem`, `IsLTIFeedbackTrajectory`, `isLTIFeedbackTrajectory_pgdFeedbackSystem_iff`, `isLTIFeedbackTrajectory_nesterov_iff`, `isLTIFeedbackTrajectory_admmProx_iff`, `isLTIFeedbackTrajectory_admmGrad_iff`, `admm_prox_iff_grad` |
| Sec. 3 & Sec. 5 (Dissipativity & convergence rates) | Eq. (8), Eq. (16) | `Dissipativity.lean` | `dissipation_sublinear_function_rate`, `dissipation_geometric_lyapunov`, `dissipation_potential_lyapunov`, `hasGeometricRate_of_potential_dissipation` |
| Sec. 4 & Appendix B (Supply rates & $\mathcal{S}$-procedure) | Eqs. (9)–(11) (sector), Eqs. (12)–(14) (slope), Theorem 1 / Eq. (15) (smooth strongly convex), Fig. 4, Appendix B ($\mathcal{S}$-procedure) | `SupplyRates.lean` | `sectorSupplyRate`, `slopeSupplyRate`, `smoothStrongConvexSupplyRate`, `smoothStrongConvexSupplyRate_le_sub` (Theorem 1), `inSlopeClass_of_inSmoothStrongConvexClass`, `inSectorClass_of_inSlopeClass`, `inSmoothStrongConvexClass_iff_inSlopeClass_real`, `inSlopeClass_zero_one_proximalMap`, `inSlopeClass_zero_one_convexProj`, `lossless_sProcedure_iff`, `sector_norm_lmi_iff_eq` |
| Sec. 6 (Case study: Gradient Descent) | Eqs. (17)–(22) | `GradientDescent.lean` | `nesterov_gd_step_identity`, `nesterov_gd_step_contraction`, `nesterov_gd_optimal_stepsize`, `polyak_symmetric_operator_bound`, `gd_dissipation_iff_gdSdpMatrix`, `gdSdpMatrix_neg_posSemidef_iff_schur`, `gdSdpMatrix_feasible_optimal`, `gd_lower_bound_quadratic`, `gdOptimalRate_optimal` |
| Sec. 7 (Case study: Nesterov's Accelerated Method) | Eqs. (23)–(29), Figs. 5–6 | `NesterovAccelerated.lean` | `nesterov_sector_dissipation_iff_lmi`, `nesterov_sector_hasGeometricRate`, `nesterov_slope_hasGeometricRate`, `NesterovSmoothSdpCert`, `nesterov_smooth_lyapunov_decay`, `nesterov_standard_tuning_analytic_cert`, `nesterov_standard_tuning_hasGeometricRate`, `nesterovTestFun1`, `nesterovTestFun2`, `nesterovTestFun2_inSmoothStrongConvexClass`, `nesterovTestFun2_axis_rate` |
| Sec. 8 (Case study: ADMM) | Eqs. (30)–(32), Fig. 7 | `ADMM.lean` | `admm_dissipation_eq_kroneckerQuadForm`, `admm_hasGeometricRate_of_sdp`, `admmOptP_posDef`, `admm_optimal_sdp_feasible`, `admm_quadratic_iterates`, `admm_quadratic_lower_bound`, `admmOptRho_lt_dengYinBound`, `admm_prox_firmNonexpansive_of_monotone_subdiff` |
| Sec. 9 (General scalable algorithm analysis) | Eqs. (33)–(34) | `Dissipativity.lean` | `kroneckerQuadForm_nonpos_iff_neg_posSemidef`, `kroneckerQuadForm_nonpos_of_sum_smul_lmi`, `hasGeometricRate_of_quadStorage_dissipation` |
