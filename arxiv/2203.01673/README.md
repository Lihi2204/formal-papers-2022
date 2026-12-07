# Mean-field nature of synchronization stability in networks with multiple interaction layers (`arXiv:2203.01673v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical theory in Charo I. del Genio, Sergio Faci-Lázaro, Jesús Gómez-Gardeñes, and Stefano Boccaletti, *Mean-field nature of synchronization stability in networks with multiple interaction layers* (`arXiv:2203.01673v2`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Commutativity of infinitesimal planar rotations (`QIsynch.tex:258-260`)**:
   - *Source statement*: Following the definition of the matrices $\mathbf{R}^{(r,s)}$ for $1 < r < s$, the text states: *"Importantly, all the $\mathbf{R^{(r,s)}}$ commute, which removes the problem of considering the order of the constitutive rotations of $\boldsymbol\Gamma^{(\alpha),\mathrm{MF}}$."*
   - *Formalization note*: Two full planar rotation matrices $\mathbf{R}^{(r,s)}(\varepsilon)$ and $\mathbf{R}^{(u,v)}(\varepsilon)$ commute identically for all $\varepsilon$ when $\{r,s\} = \{u,v\}$ or $\{r,s\} \cap \{u,v\} = \emptyset$ (`Papers.arxiv_2203_01673.planarRotation_commute_of_disjoint`). When $\{r,s\}$ and $\{u,v\}$ share one coordinate axis, their commutator $[\mathbf{R}^{(r,s)}(\varepsilon), \mathbf{R}^{(u,v)}(\varepsilon)]$ is of order $O(\varepsilon^2)$ and is nonzero for $\varepsilon \neq 0$; an explicit counterexample for $N = 4$, $\varepsilon = 1/10$, $(r,s) = (1,2)$, $(u,v) = (2,3)$ is formalized in `Papers.arxiv_2203_01673.planarRotation_not_commute_counterexample`. The construction of $\boldsymbol\Gamma^{(\alpha),\mathrm{MF}}$ remains exact at first order because the Lie-algebra increments $\mathbf{R}^{(r,s)}(\varepsilon) - \mathbf{I}$ add linearly (`Papers.arxiv_2203_01673.meanFieldGamma_eq_one_add_sum_planar`).

2. **Minor notational conventions reconciled in the formalization**:
   - In `QIsynch.tex:327` (`\eqref{MFMSF}`), the diagonal term is printed as $\lambda_j J\mathbf{H}_{\boldsymbol{\alpha}}(\mathbf{s})\boldsymbol{\eta}_j$ without the layer superscript on $\lambda_j^{(\alpha)}$, whereas lines 328, 329, and 347 include the superscript $\lambda_j^{(\alpha)}$; the formalization uses the layer-indexed eigenvalue $\lambda^{(\alpha)}_j$ throughout.
   - In `QIsynch.tex:464` (Discussion), $\varepsilon^{(\alpha)} = \sqrt{\tilde{\ell}_{\alpha,1}/(N-2)}$ is described in prose as decreasing proportionally to $\sqrt{N}$ rather than $(N-2)^{-1/2}$; the exact identity $\varepsilon^{(\alpha)} = \sqrt{\tilde{\ell}_{\alpha,0}/(N-2)}$ is proved in `Papers.arxiv_2203_01673.meanFieldAngle_eq_sqrt_normalized`.

## Source & Attribution

- **Title**: *Mean-field nature of synchronization stability in networks with multiple interaction layers*
- **Author(s)**: Charo I. del Genio, Sergio Faci-Lázaro, Jesús Gómez-Gardeñes, Stefano Boccaletti
- **Copyright**: Copyright © 2022 Charo I. del Genio, Sergio Faci-Lázaro, Jesús Gómez-Gardeñes, Stefano Boccaletti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.01673 (`arXiv:2203.01673v2`); arXiv physics.soc-ph (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all analytical derivations and algebraic identities in `QIsynch.tex` (`arXiv:2203.01673v2`) under standard Lean axioms:

1. **Multilayer Diffusive Coupling & Master Stability Projection (`Model.lean`)**:
   - Graph Laplacian construction $L^{(\alpha)}_{i,i} = \sum_j W^{(\alpha)}_{i,j}$ and $L^{(\alpha)}_{i,j} = -W^{(\alpha)}_{i,j}$ ($i \neq j$), row-sum vanishing, symmetry, and agreement with `SimpleGraph.WeightedGraph.laplacian`.
   - Nonlinear diffusive-coupling multilayer ODE (`\eqref{dynamics}`), exact Fréchet linearization, invariance of the globally synchronized manifold $\mathbf{x}_i(t) = \mathbf{s}(t)$, variational linearization around $\mathbf{s}(t)$, longitudinal $j = 0$ mode decoupling, and exact projection onto the orthonormal Laplacian eigenvectors of the reference layer (`\eqref{maineq}`).
   - Rössler oscillator local vector field $\mathbf{F}(x_1, x_2, x_3) = (-x_2 - x_3, x_1 + a x_2, b + (x_1 - c)x_3)$, linear coupling maps $\mathbf{H}_1, \mathbf{H}_2$, and their exact Fréchet derivatives (`Methods: Layer dynamics`).
2. **Spectral Overlap Matrices & Dynamical Distance (`SpectralDistance.lean`)**:
   - Spectral overlap matrices $\boldsymbol\Xi^{(\alpha,\beta)} = {\mathbf V^{(\alpha)}}^{\mathrm T}\mathbf V^{(\beta)}$ and $\boldsymbol\Gamma^{(\alpha)} = \boldsymbol\Xi^{(\alpha, 0)}$, orthogonality, composition $\boldsymbol\Xi^{(\alpha,\beta)} = \boldsymbol\Gamma^{(\alpha)}{\boldsymbol\Gamma^{(\beta)}}^{\mathrm T}$, eigenvector transformation $\mathbf V^{(\alpha)} = \mathbf V^{(0)}{\boldsymbol\Gamma^{(\alpha)}}^{\mathrm T}$, and decoupling of the uniform first eigenmode ($\Gamma^{(\alpha)}_{0,0} = 1$, $\Gamma^{(\alpha)}_{0,k} = \Gamma^{(\alpha)}_{k,0} = 0$ for $k \neq 0$).
   - Dynamical distance $\ell_{\alpha,\beta}$ (`\eqref{dyndist}`), nonnegativity, symmetry, vanishing for commuting eigenbases and identical simple-spectrum Laplacians, sharp bounds $0 \le \ell_{\alpha,\beta} \le N - 1$ (including an explicit $N = 3$ sharpness witness attaining $\ell_{\alpha,\beta} = 2$), normalized range $\tilde{\ell}_{\alpha,\beta} \in [0, 1]$, and reference-layer choice minimizing $\max_\alpha (\sigma_\alpha / \sigma_{\alpha_0}) \le 1$.
3. **Mean-Field Spectral Overlap Approximation & Angle Calibration (`MeanField.lean`)**:
   - Infinitesimal planar rotation generators $\mathbf{R}^{(r,s)}(\varepsilon)$, commutativity on disjoint 2-planes, additive Lie-algebra decomposition $\boldsymbol\Gamma^{\mathrm{MF}}(\varepsilon) = \mathbf{I} + \sum_{0 < r < s} (\mathbf{R}^{(r,s)}(\varepsilon) - \mathbf{I})$ (`\eqref{GammaMF}`), skew-symmetry of $\boldsymbol\Gamma^{\mathrm{MF}}(\varepsilon) - \mathbf{I}$, first-order orthogonality $\boldsymbol\Gamma^{\mathrm{MF}}(\varepsilon)(\boldsymbol\Gamma^{\mathrm{MF}}(\varepsilon))^{\mathrm T} = \mathbf{I} + O(\varepsilon^2)$, and symmetry of the mean-field-equivalent Laplacian $\mathbf{L}^{(\alpha),\mathrm{MF}}$.
   - Exact evaluation of the dynamical distance functional on $\boldsymbol\Gamma^{\mathrm{MF}}(\varepsilon)$ yielding $(N-1)(N-2)\varepsilon^2$, the angle calibration $\varepsilon^{(\alpha)} = \sqrt{\ell_{\alpha,0}/((N-1)(N-2))}$ (`\eqref{epsi}`), and normalized scaling $\varepsilon^{(\alpha)} = \sqrt{\tilde{\ell}_{\alpha,0}/(N-2)}$.
4. **First-Order Master Stability Reduction (`MeanFieldReduction.lean`)**:
   - Exact pairwise product table for $\Gamma^{\mathrm{MF}}_{r,k}\Gamma^{\mathrm{MF}}_{r,j}$, quantitative $O(\varepsilon^2)$ truncation bound, reduction of the double sum over $(k,r)$ to a single sum (`\eqref{MFMSF}`), collapse under sorted eigenvalues $\lambda^{(\alpha)}_0 \le \dots \le \lambda^{(\alpha)}_{N-1}$ to the absolute-difference Master Stability Equation (`\eqref{MFsync}`), direct `HasDerivAt` decomposition linking `\eqref{maineq}` to `\eqref{MFsync}`, reduction to decoupled commuting-layer equations when $\ell_{\alpha,0} = 0$, and an explicit $N = 3$ connected 2-layer Rössler network witness.

Numerical Runge–Kutta–Fehlberg ODE integrations and Monte Carlo Lyapunov exponent estimates in the numerical validation section are empirical simulations and lie outside the deductive theorem statements.

## Module Map

- `Papers/arxiv_2203_01673.lean`: Root umbrella module importing all four submodules.
- `Papers/arxiv_2203_01673/Model.lean`: `laplacianOfWeight`, `IsMultilayerTrajectory`, `isMultilayerTrajectory_sync`, `hasFDerivAt_multilayerVectorField`, `IsVariationalPerturbation`, `projected_variational_ode_eq`, `projected_variational_ode_zero_eq`, `rosslerField`, `fderiv_rosslerField_apply`.
- `Papers/arxiv_2203_01673/SpectralDistance.lean`: `spectralOverlap`, `refSpectralOverlap`, `spectralOverlap_mem_orthogonalGroup`, `dynamicalDistance`, `dynamicalDistance_eq_zero_of_eq_of_injective`, `dynamicalDistance_le_sub_one`, `exists_dynamicalDistance_eq_sub_one_three`, `normalizedDynamicalDistance_mem_Icc`, `exists_max_coupling_ratio_le_one`.
- `Papers/arxiv_2203_01673/MeanField.lean`: `planarRotation`, `planarRotation_commute_of_disjoint`, `planarRotation_not_commute_counterexample`, `meanFieldGamma`, `meanFieldGamma_eq_one_add_sum_planar`, `meanFieldGamma_sub_one_transpose`, `meanFieldGamma_orthogonal_firstOrder`, `dynamicalDistanceFunc_meanFieldGamma`, `meanFieldAngle`, `dynamicalDistanceFunc_meanFieldGamma_calibrated`, `meanFieldLaplacian_isSymm`.
- `Papers/arxiv_2203_01673/MeanFieldReduction.lean`: `meanFieldGamma_entry_mul`, `meanFieldPairFirstOrder`, `meanFieldInnerSum_eq_split`, `meanFieldInnerSum_eq_abs_of_monotone`, `meanFieldMasterStability_eq_abs`, `meanFieldMasterStability_eq_commuting_of_zero_dist`, `norm_meanFieldInnerSum_sub_abs_le`, `hasDerivAt_projectedMode_meanField_decomposition`, `exists_nondegenerate_multilayer_rossler_meanField`.
