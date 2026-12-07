# MARS: a Method for the Adaptive Removal of Stiffness in PDEs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical and discrete numerical stability results from Laurent Duchemin and Jens Eggers, *MARS: a Method for the Adaptive Removal of Stiffness in PDEs* (`arXiv:2207.10646v1`).

## Source & Attribution

- **Title**: *MARS : a Method for the Adaptive Removal of Stiffness in PDEs*
- **Author(s)**: Laurent Duchemin, Jens Eggers
- **Copyright**: Copyright © 2022 Laurent Duchemin, Jens Eggers (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.10646 (`arXiv:2207.10646v1`); DOI: https://doi.org/10.1016/j.jcp.2022.111624; arXiv math.NA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, algebraic identities, linearizations, discrete Fourier analyses, and von Neumann stability theorems across Sections 1–5 of `Stiff.tex` (`arXiv:2207.10646v1`) are formalized unconditionally inside `namespace Papers.arxiv_2207_10646`, building on `PaperLib.NumericalAnalysis.TimeIntegration.ExplicitImplicitNull` and `PaperLib.NumericalAnalysis.Quadrature.AlternatePointCotangent`. Direct floating-point time-stepping simulations and supplementary animations (`TF_movie.mpeg`, `KS_movie.mpeg`, `HS_movie.mpeg`, and numerical solution plots) are empirical numerical illustrations rather than mathematical theorems and are outside the scope of formal proof.

## Formalization Notes

None.

## Module Overview

| Module | Paper Section | Formalized Content |
| :--- | :--- | :--- |
| `Papers/arxiv_2207_10646/EinScheme.lean` | Section 1 (–) | Fourier-space and physical-space (`ZMod N`) Explicit-Implicit-Null (EIN) time-stepping, implicit equivalence, second-order Richardson extrapolation (`2 u₂ - u₁`) and error estimator (`u₁ - u₂`), unconditional stability thresholds (`λ ≥ e / 2` for 1st order, `λ ≥ (2 / 3) e` for 2nd order), explicit threshold `e < 2 / dt`, and `O(λ dt³)` local truncation error bounds (recalling `PaperLib.NumericalAnalysis.TimeIntegration.ExplicitImplicitNull`). |
| `Papers/arxiv_2207_10646/AdaptiveNoise.lean` | Section 2 (–) | Multiplicative damping spectrum update (`1.2` growth / `1 / 1.02` decay), geometric iteration and asymmetric hysteresis bounds, `2n`-point symmetric Lagrange polynomial interpolation with exact degree-`(2n - 1)` reproduction, closed-form `n = 2` stencil, and spectral noise filter multiplier `(8 / 3) sin⁴(k δα / 2)`. |
| `Papers/arxiv_2207_10646/ThinFilm.lean` | Section 3 (–) | Capillary-van der Waals non-dimensionalization of the 1D thin-film lubrication equation, linear stability dispersion `ω(k) = -h₀³ k⁴ + k² / h₀`, Rayleigh critical thickness `h₀ = 2^(-1/4) (2π)^(-1/2)` at `k = 2π`, second-order centered finite differences, discrete von Neumann eigenvalue `e(k)`, small-`k` limit `(32 / 3) π⁴ h̄³`, and explicit cutoff `k_e`. |
| `Papers/arxiv_2207_10646/KuramotoSivashinsky.lean` | Section 4 (–) | 2D Kuramoto–Sivashinsky equation on `[0, 2π]²`, zero spatial mean of the nonlinear term `𝒩(u)`, equivalence of the 9-point discrete bi-Laplacian with the iterated 5-point discrete Laplacian, discrete von Neumann eigenvalue `e(k_x, k_y)` and small-`k` asymptote `ν (k_x² + k_y²)²`, and parity decoupling of diagonal vs. diamond 2D bilinear interpolation stencils. |
| `Papers/arxiv_2207_10646/HeleShaw.lean` | Section 5 (–) | Interface unit tangent/normal frame, curvature `κ`, vortex-sheet strength `γ = S κ_α - R y_α`, linearized flat-interface curvature, periodicity of the Birkhoff–Rott cotangent kernel, alternate-point quadrature (recalling `PaperLib.NumericalAnalysis.Quadrature.AlternatePointCotangent`), derivation of the discrete dispersion `e(k) = (S N³ / L³)(1 - cos(2π k / N)) sin(2π k / N)` from flat-interface standing modes, coupled two-component EIN step, two-component noise estimator, explicit cutoff `k_e`, and critical damping `λ_c(k) = (S / 3)(2π k / L)³`. |
| `Papers/arxiv_2207_10646.lean` | All sections | Root umbrella module importing all five paper modules. |
