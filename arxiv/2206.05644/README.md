# Monte Carlo with Soft Constraints: the Surface Augmented Sampler

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Monte Carlo with Soft Constraints: the Surface Augmented Sampler*
- **Author(s)**: Ildebrando Magnani
- **Copyright**: Copyright © 2022 Ildebrando Magnani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.05644 (`arXiv:2206.05644v4`); arXiv stat.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers the mathematical definitions, algebraic and geometric identities, flat-surface scaling analysis, Markov kernel construction, $L^2_\rho(\Omega)$ self-adjointness, reversibility, stationarity of the augmented target distribution $\rho$, benchmark surface geometry, and soft-constraints Laplace limit from Ildebrando Magnani's *Monte Carlo with Soft Constraints: the Surface Augmented Sampler* (`arXiv:2206.05644v4`). Every theorem is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2206_05644`.

### Scope Notes

- **Formalized mathematical content**: Introduction (Section 1), Algorithm (Section 2), Choosing the Correct Scaling: the Flat Surface Case (Section 3), the exact analytical identities and constraint-surface geometry in Experiments (Section 4), Verifying the Invariant Measure (Section 5), and the multivariate Gaussian approximate-identity and Laplace ratio limits in Appendix A.
- **Empirical experiments**: Numerical Monte Carlo simulations, empirical histograms and autocovariance plots (Figures 1–3), and numerical acceptance-rate tables (Table 1) in Section 4 (Experiments) are empirical experiments rather than deductive mathematical theorems.
- **Source statement discrepancies**: Two minor discrepancies in `arXiv:2206.05644v4` (the degenerate ambient Gaussian normalizing integral in Section 3.1, Equation (3.4), and the ellipsoid semi-axes $s = (2, 3, 5)$ in Section 4, Experiments) are documented with compiling counterexamples and repaired formulations in [Formalization Notes](#formalization-notes).

## Module Map

- [`Papers/arxiv_2206_05644.lean`](Papers/arxiv_2206_05644/): Root module importing all nine submodules below.
- [`Papers/arxiv_2206_05644/Defs.lean`](Papers/arxiv_2206_05644/Defs.lean): Constraint surface $S = \{x \mid q(x) = 0\}$, regime partition $\Omega_1 = S^c$, $\Omega_2 = S$, soft potential $U(x) = \|q(x)\|^2$, transposed Jacobian $\nabla q(x)$, unnormalized densities $f_1, f_2$, augmented target measure $\rho$, label proposal probabilities $\lambda_{ij}(x)$, Metropolis-Hastings acceptance ratio $a_{ij}(x, y)$, tangent/normal subspaces $\mathcal{T}_x, \mathcal{N}_x$, SVD normal pseudoinverse transpose $N_x = U \Sigma^{-1} V^T$, and proposal densities $h_{ij}(x, y)$ (Equations (1.1)–(1.6), (2.1)–(2.16), and (5.1)).
- [`Papers/arxiv_2206_05644/OffMoveAndJacobian.lean`](Papers/arxiv_2206_05644/OffMoveAndJacobian.lean): Left/right inverse and orthogonality properties of $N_x$, Moore-Penrose pseudoinverse $C^+$ and pseudo-determinant $\det^*(C)$ of the degenerate normal covariance $C = \sigma_{\mathrm{prp}}^2 N_x N_x^T$ (Section 2.4, Equations (2.17)–(2.20)), existence of compact SVDs and orthonormal tangent frames, orthogonal decomposition $\mathbb{R}^{d_a} = \mathcal{T}_x \oplus \mathcal{N}_x$, equivalence of the covariance, Gram, and singular-value Off-move proposal densities (Section 2.2, Equations (2.8)–(2.13)), linearized projection Jacobian $(T_x^T T_y) c = a$ and symmetry $\det(T_y^T T_x) = \det(T_x^T T_y)$ (Section 2.5, Equation (2.21)), and a non-diagonal $3 \times 2$ witness (`offMove_joint_witness`).
- [`Papers/arxiv_2206_05644/FlatSurface.lean`](Papers/arxiv_2206_05644/FlatSurface.lean): Linear constraint maps $q(x) = A^T x$ (Section 3.1, Equation (3.2)), positive-definite multivariate Gaussian integral (`integral_gaussian_posDef`), repaired $m$-dimensional normal-subspace normalizing constant $Z_\varepsilon = \sqrt{(2\pi)^m \varepsilon^{2m} / \det(A^T A)}$ (`flat_normalSubspace_normalizingConst`, `flat_normalOrthonormal_normalizingConst`, Equation (3.4)), ambient non-integrability counterexamples for $m < d_a$ (`flat_ambient_gaussian_not_integrable_of_lt`, `flat_ambient_gaussian_not_integrable`), one-step Newton projection (`flat_newton_projection_step`), exact Off/On detailed balance (`flat_surface_detailedBalance`, `flat_surface_detailedBalance_of_newtonProj`, Equations (3.1) and (3.6)–(3.11)), $100\%$ acceptance probability (`flat_surface_accept_eq_one`), and a $2 \times 1$ witness (`flat_surface_joint_witness`).
- [`Papers/arxiv_2206_05644/SamplerKernel.lean`](Papers/arxiv_2206_05644/SamplerKernel.lean): Component Metropolis-Hastings kernels $R_{ij}$ (Section 5, Equation (5.2)), full Surface Augmented Sampler Markov kernel $R$ (Equation (5.3)), Markov property (`isMarkovKernel_componentKernel`, `isMarkovKernel_sasKernel`), piecewise representation on $\Omega_1$ and $\Omega_2$ (`sasKernel_apply_mem_off`, `sasKernel_apply_mem_on`), finiteness of $\rho$ (`isFiniteMeasure_augmentedMeasure`), compatibility with `ProbabilityTheory.acceptRejectKernel`, and pointwise detailed balance (`mhAccept_detailedBalance`, Equation (5.4)).
- [`Papers/arxiv_2206_05644/SamplerPairing.lean`](Papers/arxiv_2206_05644/SamplerPairing.lean): Component bilinear pairings $\langle \varphi, R_{ij}^\lambda \psi \rangle_\rho$ (`component_pairing_eq`, Section 5, Equation (5.5)), diagonal and off-diagonal symmetry (`diag_component_symm`, `offDiag_sum_symm`, Equations (5.6)–(5.11)), and self-adjointness of $R$ on bounded measurable functions (`sasKernel_selfAdjoint_boundedMeasurable`) and on $C_b(\Omega)$ (`sasKernel_selfAdjoint_boundedContinuous`).
- [`Papers/arxiv_2206_05644/InvariantMeasure.lean`](Papers/arxiv_2206_05644/InvariantMeasure.lean): Probability measure normalization of $\rho$ (`isProbabilityMeasure_augmentedMeasure`, Equations (2.1) and (5.1)), $L^2_\rho(\Omega)$ self-adjointness (`sasKernel_selfAdjoint_L2`, Section 5), pairing identity $(f, 1)_\rho = (f, R 1)_\rho = (R f, 1)_\rho$ (`sasKernel_pairing_one_eq`, Equation (5.12)), and reversibility and stationarity (`sasKernel_isReversible`, `sasKernel_invariant`, `sasKernel_invariant_lintegral`, `sasKernel_invariant_real`, Equation (5.13)).
- [`Papers/arxiv_2206_05644/EuclideanWitness.lean`](Papers/arxiv_2206_05644/EuclideanWitness.lean): Concrete Euclidean unit-circle witness (`sasKernel_euclidean_witness`) instantiating the augmented target measure, $1$-dimensional Hausdorff surface measure, and $\rho$-reversibility and $\rho$-invariance of $R$.
- [`Papers/arxiv_2206_05644/BenchmarkModels.lean`](Papers/arxiv_2206_05644/BenchmarkModels.lean): Local quadratic Taylor approximation of $U(x)$ near $x_s \in S$ (`softPotential_isLittleO_quadratic`, Equation (1.3)), Two-Spheres constraint geometry, constant Gram determinant $\det(\nabla q(x)^T \nabla q(x)) = 48$, and positive definiteness (`twoSpheresBenchmark_gram_det_eq`, `twoSpheresBenchmark_gram_posDef`), Ellipsoid-Sphere Jacobian and Gram determinant (`ellipsoidSphere_gram_det_eq`), emptiness of the Section 4 benchmark surface for $s = (2, 3, 5)$ (`constraintSurface_ellipsoidSphereBenchmark_eq_empty`), non-constancy of $\det(\nabla q(x)^T \nabla q(x))$ on non-empty intersections (`ellipsoidSphere_gram_det_nonconst`), and integrated autocorrelation time decomposition (`autocorr_symm_sum`, Section 4, Equation (4.4)).
- [`Papers/arxiv_2206_05644/SoftConstraintsLimit.lean`](Papers/arxiv_2206_05644/SoftConstraintsLimit.lean): Co-area disintegration (`normDet_adjoint_fderiv_eq_sqrt_det_gram`, `lintegral_mul_softDensity_eq_coarea`, `integral_mul_softDensity_eq_coarea`), Gaussian approximate-identity and Laplace limits (`integral_standardGaussian_pi`, `tendsto_gaussian_approxIdentity`, `tendsto_laplace_Z_asymp`, `tendsto_laplace_ratio`), and soft-constraints limit (`tendsto_softConstraints_limit`, Equations (1.4)–(1.5) and Appendix A, Equations (A.1)–(A.2)).

## Formalization Notes

### Source Statement Notes: `arXiv:2206.05644v4`

This section records two formalization notes regarding statements in Ildebrando Magnani, *Monte Carlo with Soft Constraints: the Surface Augmented Sampler*, `arXiv:2206.05644v4`, together with compiling counterexamples and repaired formulations in Lean 4.

### 1. Section 3.1, Equation (3.4): Degenerate Ambient Gaussian Normalizing Constant

#### Source Statement

For a linear constraint function $q(x) = A^T x$ on $\mathbb{R}^{d_a}$ with $A \in \mathbb{R}^{d_a \times m}$ of full column rank $m$, Equations (3.3)–(3.5) write
$$\pi_\varepsilon(dx) = \frac{1}{Z_\varepsilon} \exp\Big(-x^T \frac{A A^T}{2\varepsilon^2} x\Big)\,dx, \qquad Z_\varepsilon = \sqrt{\frac{(2\pi)^m \varepsilon^{2m}}{\det(A^T A)}}$$
as a density on the ambient space $\mathbb{R}^{d_a}$.

#### Discrepancy and Formalized Repair

In the paper's setting $m < d_a$ (Sections 1 and 2.2), $\dim \ker(A^T) = d_a - m \ge 1$. Consequently, the quadratic form $x^T A A^T x = \|A^T x\|^2$ vanishes along the nontrivial subspace $\ker(A^T)$, so the ambient function $x \mapsto \exp(-x^T A A^T x / (2\varepsilon^2))$ is constant along $\ker(A^T)$ and is not Lebesgue-integrable over $\mathbb{R}^{d_a}$ (its Lebesgue integral is $+\infty$, and its Bochner integral equals $0$). The expression $\sqrt{(2\pi)^m \varepsilon^{2m} / \det(A^T A)}$ is instead the normalizing constant of the restriction of $\exp(-x^T A A^T x / (2\varepsilon^2))$ to the $m$-dimensional normal subspace $\mathcal{N}_x = \mathrm{col}(A) = \mathrm{col}(U)$, which does not affect the Off/On detailed balance derivation in Equations (3.6)–(3.11) because $Z_\varepsilon$ cancels from the unnormalized density $f_1(y) = k_1 \exp(-U(y)/(2\varepsilon^2))$.

- **Counterexamples** (`Papers/arxiv_2206_05644/FlatSurface.lean`):
  - `Papers.arxiv_2206_05644.flat_ambient_gaussian_not_integrable_of_lt`: proves for every $m < d_a$, every matrix $A \in \mathbb{R}^{d_a \times m}$, and every $\varepsilon > 0$ that $x \mapsto \exp(-\|A^T x\|^2 / (2\varepsilon^2))$ is not Lebesgue-integrable on $\mathbb{R}^{d_a}$ and its Bochner integral equals $0$.
  - `Papers.arxiv_2206_05644.flat_ambient_gaussian_not_integrable`: concrete $(d_a, m) = (2, 1)$ counterexample with $A = (1, 0)^T$ and $\varepsilon = 1$ ($\det(A^T A) = 1 > 0$, non-integrable on $\mathbb{R}^2$ with Bochner integral $0 \neq \sqrt{2\pi}$).
- **Repaired Formulations** (`Papers/arxiv_2206_05644/FlatSurface.lean`):
  - `Papers.arxiv_2206_05644.flat_normalSubspace_normalizingConst`: proves $\int_{\mathbb{R}^m} \exp(-u^T (A^T A) u / (2\varepsilon^2))\,du = \sqrt{(2\pi)^m \varepsilon^{2m} / \det(A^T A)}$ for full-column-rank $A$.
  - `Papers.arxiv_2206_05644.flat_normalOrthonormal_normalizingConst`: proves $\int_{\mathbb{R}^m} \exp(-\|A^T (U u)\|^2 / (2\varepsilon^2))\,du = \sqrt{(2\pi)^m \varepsilon^{2m} / \det(A^T A)}$ directly over the $m$-dimensional normal subspace spanned by the orthonormal left singular vectors $U$ of $A$.

### 2. Section 4 (Experiments), Ellipsoid-Sphere Model: Empty Constraint Surface for Semi-Axes $s = (2, 3, 5)$

#### Source Statement

In Section 4 (Experiments), the Ellipsoid-Sphere benchmark defines $q(x) = (q_1(x), q_2(x))$ on $\mathbb{R}^3$ by
$$q_1(x) = |x - c_1|^2 - r_1^2, \qquad q_2(x) = \frac{(x_1 - c_{2,1})^2}{s_1^2} + \frac{(x_2 - c_{2,2})^2}{s_2^2} + \frac{(x_3 - c_{2,3})^2}{s_3^2} - 1$$
with centers $c_1 = (0, 0, 1)$, $c_2 = (0, -1, 0)$, radius $r_1 = \sqrt{2}$, and semi-axes $s_1 = 2$, $s_2 = 3$, $s_3 = 5$, and considers the hard constraint surface $S = \{x \in \mathbb{R}^3 \mid q(x) = 0\}$.

#### Discrepancy and Formalized Repair

With these specific parameters, the sphere $q_1(x) = x_1^2 + x_2^2 + (x_3 - 1)^2 - 2 = 0$ lies strictly inside the ellipsoid $q_2(x) < 0$: for every $x = (x_1, x_2, x_3) \in \mathbb{R}^3$ with $q_1(x) = 0$,
$$q_2(x) = q_2(x) - \frac{1}{4} q_1(x) = -\frac{5}{36}\Big(x_2 - \frac{4}{5}\Big)^2 - \frac{21}{100}\Big(x_3 - \frac{25}{21}\Big)^2 - \frac{53}{210} \le -\frac{53}{210} < 0,$$
so $S = \emptyset$. Choosing slightly smaller semi-axes such as $s = (5/3, 2, 5/4)$ with the same centers $c_1, c_2$ and radius $r_1 = \sqrt{2}$ yields a non-empty intersection curve containing $(0, 1, 0)$ and $(1, -1, 1)$ along which $\det(\nabla q(x)^T \nabla q(x))$ is non-constant, preserving the qualitative behavior described in Section 4.

- **Counterexample and Non-Empty Witness** (`Papers/arxiv_2206_05644/BenchmarkModels.lean`):
  - `Papers.arxiv_2206_05644.constraintSurface_ellipsoidSphereBenchmark_eq_empty`: proves `constraintSurface ellipsoidSphereBenchmarkConstraint = ∅` for $c_1 = (0, 0, 1)$, $c_2 = (0, -1, 0)$, $r_1 = \sqrt{2}$, and $s = (2, 3, 5)$.
  - `Papers.arxiv_2206_05644.ellipsoidSphere_gram_det_nonconst`: proves for $c_1 = (0, 0, 1)$, $c_2 = (0, -1, 0)$, $r_1 = \sqrt{2}$, and $s = (5/3, 2, 5/4)$ that $x_1 = (0, 1, 0)$ and $x_2 = (1, -1, 1)$ both lie in $S$ and satisfy $\det(\nabla q(x_1)^T \nabla q(x_1)) \neq \det(\nabla q(x_2)^T \nabla q(x_2))$.
