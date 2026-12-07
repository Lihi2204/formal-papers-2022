# Min-Max Polarization for Certain Classes of Sharp Configurations on the Sphere (`arXiv:2203.13756v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Min-Max Polarization for Certain Classes of Sharp Configurations on the Sphere*
- **Author(s)**: Sergiy Borodachov
- **Copyright**: Copyright © 2023 Sergiy Borodachov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.13756 (`arXiv:2203.13756v1`); DOI: https://doi.org/10.1007/s00365-023-09661-1; Constructive Approximation
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, constructions, lemmas, propositions, theorems, and corollaries in `main.tex` are formalized across seven paper modules:

- `Papers/arxiv_2203_13756/Defs.lean`: Chordal distance and inner-product identities on $S^d$, configuration potentials $p_f(\mathbf{x}, \omega_N)$ and $p^g(\mathbf{x}, \omega_N)$, extremal polarization constants $Q_f(\omega_N; S^d)$, $P_f(\omega_N; S^d)$, and $\mathcal{Q}_f(S^d, N)$, dot-product sets $D(\mathbf{z}, \omega_N)$, strict complete monotonicity on $(0, 4]$, antipodal configurations, $m$-sharp and strongly $m$-sharp configurations (Definition 2.1), and explicit configuration witnesses (`antipodalPairConfig`, `equilateralTriangleConfig`, `Quadrature.crossPolytopeSphereConfig`).
- `Papers/arxiv_2203_13756/RolleZeros.lean` & `Papers/arxiv_2203_13756/HermiteInterp.lean`: Iterated Rolle zero-counting, convex secant bounds, and the Hermite interpolation upper bound (Lemma 3.1).
- `Papers/arxiv_2203_13756/DesignBounds.lean`: Funk–Hecke zonal integral identity via $\mathrm{Beta}(d/2, d/2)$, constancy of polynomial zonal sums on spherical designs (Lemma 3.2), distinct inner-product lower bound for even-strength spherical designs (Lemma 3.3), absence of inner product $-1$ in strongly sharp configurations (Lemma 3.4), and the Delsarte–Yudin polynomial majorant criterion (Lemma 3.5).
- `Papers/arxiv_2203_13756/SharpMaxima.lean`: Global maximum attainment and strict-concavity / strict-convexity uniqueness of global maximizers for strongly $m$-sharp configurations (Theorem 2.3) and antipodal $m$-sharp configurations (Theorem 2.4).
- `Papers/arxiv_2203_13756/CompletelyMonotonePotentials.lean`: Smoothness and derivative convexity/concavity of completely monotone kernels on $(0, 4]$, double-sum potential–energy identities, density of injective configurations in $(S^d)^N$ ($d \ge 1$), and strict complete monotonicity of shifted Riesz ($0 < s < 2$) and Gaussian ($\sigma > 0$) kernels.
- `Papers/arxiv_2203_13756/Polarization.lean`: Theorem 5.1 (, building on Cohn–Kumar universal optimality in `PaperLib.NumericalAnalysis.SphericalDesign.UniversalOptimality`), Problem 1.2, Theorem 2.5, Corollary 2.6 ( / ), and Corollary 2.7 ( / ), together with joint non-vacuity checks on `equilateralTriangleConfig` and `crossPolytopeSphereConfig`.

## Module Structure

| Module | Paper Section | Key Declarations |
|---|---|---|
| `Papers/arxiv_2203_13756/Defs.lean` | Sections 1–2 (Def. 2.1) | `spherePotential`, `zonalPotential`, `maxSpherePotential`, `minSpherePotential`, `minMaxSpherePotential`, `dotProductSet`, `IsStrictCompletelyMonotoneOnIocFour`, `IsAntipodalConfig`, `IsStronglySharpConfig`, `antipodalPairConfig`, `equilateralTriangleConfig` |
| `Papers/arxiv_2203_13756/RolleZeros.lean` | Section 3 (Lemma 3.1 Rolle chain) | `rolle_step_finset`, `rolle_first_step_with_double_nodes`, `rolle_iterate_finset`, `exists_three_zeros_iteratedDeriv_of_hermite_zeros`, `three_point_convex_quadratic`, `convexOn_chord_majorant_Icc` |
| `Papers/arxiv_2203_13756/HermiteInterp.lean` | Section 3 (Lemma 3.1) | `hermiteNodePoly`, `exists_hermiteInterp_poly`, `exists_hermiteInterp_ge` |
| `Papers/arxiv_2203_13756/DesignBounds.lean` | Section 3 (`(FnH)`, Lemmas 3.2–3.5) | `integral_sphere_zonal_eq_beta`, `integral_sphere_zonal_const_of_unitSphere`, `integral_sphere_zonal_pos`, `zonalPotential_poly_eq_const`, `card_dotProductSet_ge_of_even_design`, `neg_one_notMem_pairInnerProducts_of_isStronglySharpConfig`, `zonalPotential_le_of_poly_majorant`, `zonalPotential_lt_of_poly_majorant_of_not_subset` |
| `Papers/arxiv_2203_13756/SharpMaxima.lean` | Sections 2 & 4 (Theorems 2.3–2.4) | `isMaxOn_spherePotential_of_isStronglySharpConfig`, `eq_maxSpherePotential_iff_mem_range_of_isStronglySharpConfig`, `isMaxOn_spherePotential_of_isAntipodal_isSharpConfig`, `eq_maxSpherePotential_iff_mem_range_of_isAntipodal_isSharpConfig` |
| `Papers/arxiv_2203_13756/CompletelyMonotonePotentials.lean` | Section 2 & Section 5 (Lemmas for Thm. 2.5 & Cors. 2.6–2.7) | `convexOn_even_iteratedDeriv_of_completelyMonotoneOn_Ioc`, `concaveOn_odd_iteratedDeriv_of_completelyMonotoneOn_Ioc`, `mul_maxSpherePotential_eq_pairChordalEnergy_add_of_sharp_or_antipodal`, `exists_injective_approx_unitSphere`, `pairChordalEnergy_le_of_forall_injective`, `isStrictCompletelyMonotoneOnIocFour_shifted_neg_rpow_half`, `isStrictCompletelyMonotoneOnIocFour_exp_neg_mul` |
| `Papers/arxiv_2203_13756/Polarization.lean` | Section 5 & Section 2 (Thm. 5.1, Prob. 1.2, Thm. 2.5, Cors. 2.6–2.7) | `pairChordalDistances`, `cohn_kumar_finset_universal_optimality`, `cohn_kumar_finset_eq_iff`, `maxSpherePotential_le_of_sharp_or_antipodal`, `maxSpherePotential_eq_minMaxSpherePotential_of_sharp_or_antipodal`, `eq_sharp_of_maxSpherePotential_eq_of_sharp_or_antipodal`, `minSpherePotential_rpow_le_of_sharp_or_antipodal`, `sInf_sum_norm_rpow_le_of_sharp_or_antipodal`, `eq_sharp_of_minSpherePotential_rpow_eq_of_sharp_or_antipodal`, `maxSpherePotential_exp_le_of_sharp_or_antipodal`, `eq_sharp_of_maxSpherePotential_exp_eq_of_sharp_or_antipodal` |
| `Papers/arxiv_2203_13756.lean` | Top-level export | Re-exports all seven paper modules |
