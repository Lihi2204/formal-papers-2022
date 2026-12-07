# The Generalized Elastic Net (`arXiv:2211.00292v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The Generalized Elastic Net for least squares regression with network-aligned signal and correlated design*
- **Author(s)**: Huy Tran, Sansen Wei, Claire Donnat
- **Copyright**: Copyright © 2022 Huy Tran, Sansen Wei, Claire Donnat (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.00292 (`arXiv:2211.00292v2`); DOI: https://doi.org/10.1109/TSIPN.2025.3617171; arXiv stat.ME (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

The formalization covers all compiled mathematical definitions, constructions, lemmas, propositions, theorems, corollaries, and algorithmic convergence results in `arXiv:2211.00292v2` (Sections 1–3 and Appendices A–B), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) while reusing canonical carriers and Gaussian comparison and concentration theorems from `Mathlib`, `TauCeti`, and `PaperLib`. Section 4 and Appendix C contain empirical simulations, runtime plots, and real-data processing benchmarks with no mathematical theorems or proofs.

## Module Map (`Papers.arxiv_2211_00292`)

| Module | Contents & Source Correspondence |
| :--- | :--- |
| `Papers/arxiv_2211_00292.lean` | Top-level umbrella re-exporting all 17 leaf modules. |
| `Papers/arxiv_2211_00292/Defs.lean` | `ℓ_∞`/`ℓ_q` coordinate functionals, support restrictions, `IsJumpSparse` (Eq. (2)) and `IsLqAligned` (Eq. (3)) on `EuclideanSpace.l0Norm`/`EuclideanSpace.l1Norm` (`PaperLib.Optimization.SparseSphere.Basic`), `gammaMax`/`gammaMin` delegating to `Matrix.IsHermitian.maxEigenvalue`/`minEigenvalue` (`PaperLib.Analysis.Matrix.HermitianInverse`), Rayleigh & Loewner bounds, `CFC.sqrt` quadratic identity (Section 1.5). |
| `Papers/arxiv_2211_00292/Incidence.lean` | Graph incidence matrix `graphIncMatrix` (Eq. (9)), Laplacian factorization, `kerProj`, `kerDim` (`= card ConnectedComponent`), `invScalingFactor` (`ρ(Γ)`, Eq. (10)), `projInvScalingFactor`, `compatibilityFactor` (Eq. (11)), isomorphism invariance. |
| `Papers/arxiv_2211_00292/Model.lean` | GEN objective `genObjective` (Eq. (4)), minimizer existence, augmented least-squares equivalence (Eqs. (12)–(13)), Gaussian linear regression model `IsGaussianDesignModel` (Eq. (1)), `canonicalGaussianDesignMeasure`. |
| `Papers/arxiv_2211_00292/Computation.lean` | Dual quadratic objective `dualQuadObjective` (Section 3), primal-dual relation, dual coordinate descent `dualCDIter` (Algorithm 1), Tseng block-coordinate convergence. |
| `Papers/arxiv_2211_00292/InteriorPoint.lean` | Perturbed KKT residual `ipResidual`, surrogate duality gap, Schur-complement Newton system PD property `posDef_ipSchurMatrix`, interior-point optimality `ipOptimality_of_zero_tol` (Appendix B, Algorithm 2). |
| `Papers/arxiv_2211_00292/GraphScaling.lean` | Bounded-degree inverse scaling bound (Lemma 6.5), complete graph & star graph `pinv` and `invScalingFactor` (Lemmas 2.4–2.5), chain graph spectral projections & truncated projection bound (Appendix A). |
| `Papers/arxiv_2211_00292/GridScaling.lean` | 2D grid (Lemma 2.2, Lemma 6.6) and `r`-dimensional grid (Lemma 2.3, Lemma 6.7, `r ≥ 3`) upper and lower inverse scaling bounds. |
| `Papers/arxiv_2211_00292/NoiseBounds.lean` | Anderson Gaussian comparison (Lemma 6.1), kernel-projection noise bound (Lemma 6.3), Moore-Penrose pseudoinverse `ℓ_∞` noise bound (Lemma 6.4). |
| `Papers/arxiv_2211_00292/GaussianDesign.lean` | Gordon Gaussian min-max lower bound and random Gaussian design restricted eigenvalue bounds (Lemma 2.1 / Lemma 6.2, Corollary 6.1) with explicit constants `reConst1 = 200`, `reConst2 = 1/64`. |
| `Papers/arxiv_2211_00292/MainTheorem.lean` | Deterministic GEN oracle inequality and main probabilistic oracle bound (Theorem 2.1 / Theorem 6.1, Eqs. (14)–(17)). |
| `Papers/arxiv_2211_00292/OracleCorollaries.lean` | Jump-sparse (Corollary 2.1, Eqs. (18)–(19)), `ℓ₁`-sparse (Corollary 2.2, Eqs. (20)–(21)), `ℓ_q`-aligned (Corollary 2.3, Eq. (22)), and Elastic Net (Section 2.2, Eq. (23)) specializations. |
| `Papers/arxiv_2211_00292/EigenImprovement.lean` | Section 2.2 minimum-eigenvalue improvement bounds (Eqs. (24)–(25)). |
| `Papers/arxiv_2211_00292/GridBounds.lean` | Graph-specific error bounds for the 2D grid (Corollary 2.4, Eqs. (26)–(29)) and `r`-dimensional grid (Corollary 2.5, Eqs. (30)–(33)). |
| `Papers/arxiv_2211_00292/GraphBounds.lean` | Graph-specific error bounds for the complete graph (Corollary 2.6, Eqs. (34)–(37)) and star graph (Corollary 2.7, Eqs. (38)–(41)). |
| `Papers/arxiv_2211_00292/ChainTheorem.lean` | Spectral-truncation chain-graph prediction and estimation bounds (Theorem 2.2 / Theorem 6.2, Eq. (42)). |
| `Papers/arxiv_2211_00292/NonVacuity.lean` | `gammaMax_one`/`gammaMin_one` and joint intended-domain non-vacuity witness for the complete graph and Section 2.2 on `canonicalGaussianDesignMeasure`. |
| `Papers/arxiv_2211_00292/NonVacuityFamilies.lean` | Joint intended-domain non-vacuity witnesses for 2D grid, 3D (`r = 3`) grid, star graph, Theorem 2.2 (chain graph), and Elastic Net on `canonicalGaussianDesignMeasure`. |

## Formalization Notes

- **Paper**: Huy Tran, Sansen Wei, and Claire Donnat, *The Generalized Elastic Net for least squares regression with network-aligned signal and correlated design*, `arXiv:2211.00292v2` (2022; updated 2025), DOI: `10.1109/TSIPN.2025.3617171`.
- **Axioms**: Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.
