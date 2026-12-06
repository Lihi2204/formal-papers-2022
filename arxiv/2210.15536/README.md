# Formalization of *Recovery of a potential on a quantum star graph from Weyl's matrix* (`arXiv:2210.15536v1`)

## Source & Attribution

- **Title**: *Recovery of a potential on a quantum star graph from Weyl's matrix*
- **Author(s)**: Sergei A. Avdonin, Kira V. Khmelnytskaya, Vladislav V. Kravchenko
- **Copyright**: Copyright © 2022 Sergei A. Avdonin, Kira V. Khmelnytskaya, Vladislav V. Kravchenko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.15536 (`arXiv:2210.15536`); DOI: https://doi.org/10.3934/ipi.2023034; Inverse Problems and Imaging, 2024,18(1) 311-325
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`/`## Formalization Notes` files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization covers Sections 2–7 of `arXiv:2210.15536v1` (`Weyl3.tex`), including all mathematical definitions, direct and inverse algebraic systems, NSBF representations (Theorem 4.1), characteristic-zero approximation and multiplicity conservation (Theorem 6.1), the unified six-step inverse-problem pipeline, and the nine-edge star graph and sample-grid instantiations of Section 7 (Example 1).

All declarations across `Papers/arxiv_2210_15536/` and the supporting regular Sturm–Liouville modules in `PaperLib/Analysis/SturmLiouville/` rely strictly on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). Zero external axioms, zero conjectures, and zero `sorry`s are used.

## Module Architecture

### Paper Modules (`Papers/arxiv_2210_15536/`)

* `Papers.arxiv_2210_15536` (`Papers/arxiv_2210_15536.lean`): root umbrella exporting the complete formalization.
* `Papers.arxiv_2210_15536.StarGraphWeyl`: Sections 2–3 — star graph data (`StarGraphData`), Carathéodory vertex continuity and Kirchhoff–Neumann conditions (`IsGraphSolution`), uniqueness of the non-real Dirichlet boundary value problem (`unique_dirichlet_isGraphSolution_of_im_ne_zero`), fundamental systems $(\varphi_i, S_i)$, Weyl matrix characterization `IsWeylMatrixAt`, symmetry (`isSymm_of_isWeylMatrixAt`), Dirichlet-to-Neumann property, and uniqueness.
* `Papers.arxiv_2210_15536.DirectProblem`: Section 5 — direct $M \times M$ linear algebraic system $\mathbf{A}(\rho)\overrightarrow{\mathbf{M}}_i(\rho^2) = \mathbf{b}_i(\rho)$, non-singularity of $\mathbf{A}(\rho)$ for $\rho^2 \notin \mathbb{R}$ (`isUnit_directSystemMatrix`), constructive Weyl matrix `weylMatrix`, and symmetry.
* `Papers.arxiv_2210_15536.EdgeNSBF`: Section 4 — edgewise NSBF representations (`hasSum_edgePhi_nsbf`, `hasSum_edgeSin_nsbf`, `hasSum_edgePhiDeriv_nsbf`, `hasSum_edgeSinDeriv_nsbf`), starting-coefficient formulas (`edgePhiCoeff_zero_eq`, `edgeSinCoeff_zero_eq`, derivative forms), compact and strip uniform convergence, $\mathrm{Re}\,\rho$-independent real-axis bounds, `theorem_4_1_nsbf`, and recovery $q_i = g''_{i,0} / (g_{i,0} + 1)$ (`eq_div_edgePhiCoeff_zero_add_one`).
* `Papers.arxiv_2210_15536.InverseWeylReduction`: Subsection 6.1 — cyclic indexing (`cycSucc`, `type2IndexSet`), exact infinite-series equations `\eqref{type1}`/`\eqref{type2}`, truncated $M_k = 0$ (`type1Matrix`) and general $M_k$-subset (`subsetSystemMatrix`) systems, sup-norm residual bounds, convergence to zero as $N \to \infty$, and equation/unknown thresholds (`card_type1Unknowns_le_iff`, `ceil_fullSystem_le_iff`).
* `Papers.arxiv_2210_15536.TwoSpectraInverse`: Subsection 6.3 — right-endpoint solution $T_i(\rho, x)$ (`edgeTerm`), Steps (3)–(6) recovering $\{t_{i,n}(0)\}$ from Dirichlet–Dirichlet roots (`tendsto_ddTermCoeff_residual_zero`), real nonzero multipliers $\beta_{i,k}$ from Neumann–Dirichlet roots (`edgeMultiplier`, `tendsto_edgeTermPartial_zero_eq_inv_edgeMultiplier`), the $K_N \times 2(N_c + 1)$ interior linear system (`interiorSystemMatrix`), and potential recovery (`twoSpectra_potential_recovery`, `twoSpectra_inverse_steps`).
* `Papers.arxiv_2210_15536.InverseProblem`: Subsections 6.2–6.3 — eigenvalue characterizations of $S_i(\cdot, L_i)$, $T_i(\cdot, 0)$, and $\varphi_i(\cdot, L_i)$, `theorem_6_1_edge_zeros_close`, simultaneous graph-wide `theorem_6_1_zeros_close`, and the unified six-step reconstruction pipelines `inverse_problem_six_step_pipeline` and `inverse_problem_six_step_from_weylMatrix`.
* `Papers.arxiv_2210_15536.Examples`: Section 7 (Example 1) — nine-edge benchmark star graph `example1Graph`, piecewise quadratic saddle potential `example1SaddlePotential`, continuity and $L^2(0, L_i)$ verification for $q_1, \dots, q_9$, non-real spectral grids `example1UniformGrid190`, `example1LogGrid90`, and `example1LogGrid30`, Weyl-matrix non-singularity, threshold checks (`example1_uniform190_threshold`, `example1_log30_thresholds`), and direct instantiations of Theorems 4.1, 6.1, and the full six-step pipeline (`example1_uniform190_inverse_pipeline`, `example1_log30_full_inverse_pipeline`).

### Reusable Sturm–Liouville Library Modules (`PaperLib/Analysis/SturmLiouville/`)

* `LegendreBessel`, `FundamentalSolutions`, `Transmutation`, `SpectralAsymptotics`, `StripAsymptotics`, `TransmutationIntegral`, `NeumannBessel`, `NeumannBesselBounds`, `Spectra`, `CharacteristicZeros`: paper-independent $L^2$-potential Carathéodory Sturm–Liouville theory, Povzner–Levitan transmutation, Neumann series of spherical Bessel functions (NSBF), regular DD/ND spectral characterizations, high-imaginary zero-free strips, and Rouché multiplicity-conserving characteristic-zero approximation.

## Scope Notes and Errata

* **Empirical computations in Section 7**: Floating-point numerical plots (Figures 1–2), relative error values (`~0.047` for $q_6$ at $x = 0$), MATSLISE floating-point comparisons (Tables 1–2), and Matlab runtime remarks in Section 7 are empirical numerical illustrations rather than mathematical theorems; the underlying star graph, potentials, grids, non-reality properties, Weyl-matrix well-posedness, parameter thresholds, and analytical pipeline theorems are formally proved in `Examples.lean`.
* **Source discrepancies**: None.
