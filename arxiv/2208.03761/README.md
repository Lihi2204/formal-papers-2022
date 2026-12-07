# An Empirical Analysis of the Laplace and Neural Tangent Kernels (`arXiv:2208.03761v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record minor formula discrepancies and formalization refinements identified during
the Lean 4 formalization of Ronaldas Paulius Lencevičius, *"An Empirical Analysis of the Laplace and
Neural Tangent Kernels"* (`arXiv:2208.03761v2`, `thesis.tex`, California State University's
ScholarWorks, Summer 2022). For each item, the compiled source statement is compared with the
mathematically exact identity proved in the Lean 4 modules.

---

### 1. Exponent Denominator in the Laplace Kernel Reduction (`arXiv:2208.03761v2`, `thesis.tex`, Section 4.1, Eq. (4.5))

- **Source Location**: `arXiv:2208.03761v2` (`thesis.tex`), Chapter 4, Section 4.1 (*Matérn Class
  of Kernels*), Equations (4.3) and (4.5).
- **Source Statement**: After defining the Matérn kernel in Eq. (4.3) with scaled distance argument
  $r = \sqrt{2\nu}\,\|\mathbf{x} - \mathbf{z}\|/\ell$, the text states that setting $\nu = 1/2$
  simplifies Eq. (4.3) to the Laplace kernel displayed in Eq. (4.5) as
  $$k_{\mathrm{Laplace}}(\mathbf{x}, \mathbf{z}; \ell)
    = \exp\!\left(-\frac{\|\mathbf{x} - \mathbf{z}\|}{\ell^2}\right),$$
  while Section 4.4, Eq. (4.16) uses the linear denominator $\ell$ when solving
  $\exp(-\|\mathbf{x} - \mathbf{z}\|/\ell) = \ddot{k}_{\mathrm{NTK}}(\mathbf{x}, \mathbf{z}; D, \beta)$
  to obtain $\ell = -\|\mathbf{x} - \mathbf{z}\|/\ln \ddot{k}_{\mathrm{NTK}}(\mathbf{x}, \mathbf{z}; D, \beta)$.
- **Mathematical Comparison**: At $\nu = 1/2$, the factor $\sqrt{2\nu} = 1$ and the modified Bessel
  function of the second kind satisfies
  $K_{1/2}(r) = \sqrt{\pi/(2r)}\,e^{-r}$ with $\Gamma(1/2) = \sqrt{\pi}$, so Eq. (4.3) evaluates
  identically to $\exp(-\|\mathbf{x} - \mathbf{z}\|/\ell)$ with a linear length-scale $\ell$ in the
  denominator rather than $\ell^2$. For distinct points $\mathbf{x} \neq \mathbf{z}$ and $\ell > 0$,
  the two expressions agree if and only if $\ell = 1$.
- **Formalization in `Papers/arxiv_2208_03761/Kernels.lean`**:
  - Repaired reduction (`maternKernel_one_half_eq_laplaceKernel`): for all $\ell > 0$ and
    $\mathbf{x}, \mathbf{z}$, `maternKernel (1 / 2) ℓ x z = laplaceKernel ℓ x z`.
  - Equivalence condition (`laplaceKernel_eq_laplaceKernelSqScale_iff`): for $\ell > 0$ and
    $\mathbf{x} \neq \mathbf{z}$,
    `laplaceKernel ℓ x z = laplaceKernelSqScale ℓ x z ↔ ℓ = 1`.
  - Counterexample (`exists_maternKernel_one_half_ne_laplaceKernelSqScale`): on $\mathbb{R}^2$ with
    $\mathbf{x} = (1, 0)$, $\mathbf{z} = (0, 0)$, and $\ell = 2 > 0$,
    `maternKernel (1 / 2) ℓ x z ≠ laplaceKernelSqScale ℓ x z`.

---

### 2. Unit Diagonal Normalization of $\ddot{k}_{\mathrm{NTK}}$ (`arXiv:2208.03761v2`, `thesis.tex`, Section 4.2, Eq. (4.13))

- **Source Location**: `arXiv:2208.03761v2` (`thesis.tex`), Chapter 4, Section 4.2 (*Neural Tangent
  Kernel*), Definition 8.2, Equations (4.8)–(4.13).
- **Source Statement**: Following Definition 8.2, the text introduces the normalized recursive neural
  tangent kernel in Eq. (4.13),
  $$\ddot{k}_{\mathrm{NTK}}(\mathbf{x}, \mathbf{z}; L + 1, \beta)
    = \frac{1}{(L + 1)(\beta^2 + 1)}\,k_{\mathrm{NTK}}(\mathbf{x}, \mathbf{z}; L + 1, \beta),$$
  and states that this normalization ensures
  $\ddot{k}_{\mathrm{NTK}}(\mathbf{x}, \mathbf{x}; L + 1, \beta) = 1$ for all
  $\mathbf{x} \in \mathbb{R}^d$ (while Definition 8.2 defines the infinite NTK for inputs on the
  unit sphere $\mathbb{S}^{d-1}$).
- **Mathematical Comparison**: For any non-zero $\mathbf{x} \in \mathbb{R}^d$, induction on the
  layer index $h$ yields $\Sigma^{(h)}(\mathbf{x}, \mathbf{x}) = \|\mathbf{x}\|^2$,
  $\lambda^{(h)}(\mathbf{x}, \mathbf{x}) = 1$, and
  $\dot{\Sigma}^{(h+1)}(\mathbf{x}, \mathbf{x}) = \kappa_0(1) = 1$, so
  $$\Theta^{(L)}(\mathbf{x}, \mathbf{x}; \beta) = (L + 1)(\|\mathbf{x}\|^2 + \beta^2), \qquad
    \ddot{k}_{\mathrm{NTK}}(\mathbf{x}, \mathbf{x}; L + 1, \beta)
    = \frac{\|\mathbf{x}\|^2 + \beta^2}{\beta^2 + 1}$$
  (while at $\mathbf{x} = \mathbf{0}$, $\Theta^{(L)}(\mathbf{0}, \mathbf{0}; \beta) < (L + 1)(\beta^2 + 1)$).
  Consequently, $\ddot{k}_{\mathrm{NTK}}(\mathbf{x}, \mathbf{x}; L + 1, \beta) = 1$ holds if and
  only if $\|\mathbf{x}\| = 1$, i.e., precisely on the unit sphere $\mathbb{S}^{d-1}$.
- **Formalization in `Papers/arxiv_2208_03761/Kernels.lean`**:
  - General non-zero diagonal formula (`normalizedNTK_self_of_ne_zero`) and unit-sphere identity
    (`normalizedNTK_self_of_mem_unitSphere`).
  - Necessary and sufficient characterization (`normalizedNTK_self_eq_one_iff`):
    `normalizedNTK L β x x = 1 ↔ ‖x‖ = 1`.
  - Counterexample (`exists_normalizedNTK_self_ne_one`): for $\mathbf{x} = (2, 0) \in \mathbb{R}^2 \setminus \{\mathbf{0}\}$,
    `normalizedNTK L β x x ≠ 1` for every depth $L$ and bias parameter $\beta$.

---

### 3. Leading Product in the Factored $\beta$-Derivative of $\Theta^{(L)}$ (`arXiv:2208.03761v2`, `thesis.tex`, Appendix A, Proposition 2)

- **Source Location**: `arXiv:2208.03761v2` (`thesis.tex`), Appendix A, Proposition 2.
- **Source Statement**: Proposition 2 states the partial derivative of $\Theta^{(L)}$ with respect
  to $\beta$ in factored form as
  $$\frac{\partial \Theta^{(L)}}{\partial \beta}
    = 2\beta \left(\prod_{i=1}^{L} \Sigma^{(i)}\right)
      \left(1 + \sum_{i=1}^{L} \left(\prod_{j=1}^{i} \dot{\Sigma}^{(j)}\right)^{-1}\right).$$
- **Mathematical Comparison**: In the proof immediately following Proposition 2, expanding the
  recurrence $\frac{\partial \Theta^{(L)}}{\partial \beta}
  = \frac{\partial \Theta^{(L-1)}}{\partial \beta}\dot{\Sigma}^{(L)} + 2\beta$ produces the sum of
  derivative-covariance products
  $$\frac{\partial \Theta^{(L)}}{\partial \beta}
    = 2\beta \left(1 + \sum_{i=1}^{L} \prod_{j=i}^{L} \dot{\Sigma}^{(j)}\right).$$
  Factoring out the full product from this sum when every $\dot{\Sigma}^{(j)} \neq 0$ yields the
  leading factor $\prod_{i=1}^{L} \dot{\Sigma}^{(i)}$ (with derivative dot), rather than
  $\prod_{i=1}^{L} \Sigma^{(i)}$ (without the dot).
- **Formalization in `Papers/arxiv_2208_03761/Kernels.lean`**:
  - Exact unfactored derivative (`hasDerivAt_ntkTheta_beta`, `deriv_ntkTheta_beta`) and factored
    derivative with $\prod_{i=1}^L \dot{\Sigma}^{(i)}$ (`hasDerivAt_ntkTheta_beta_factored`).
  - Counterexample (`exists_deriv_ntkTheta_ne_printed_sigma_prod`): on the unit circle
    $\mathbb{S}^1 \subset \mathbb{R}^2$ with $\mathbf{x} = (1, 0)$, $\mathbf{z} = (0, 1)$,
    $L = 1$, and $\beta = 1$, the exact derivative is $\frac{\partial \Theta^{(1)}}{\partial \beta} = 3$,
    whereas the expression with $\prod_{i=1}^{1} \Sigma^{(i)} = \Sigma^{(1)}(\mathbf{x}, \mathbf{z}) = 1/\pi$
    evaluates to $6/\pi \neq 3$.

---

### 4. Depth Normalization Factor in the Large-$\beta$ Limit (`arXiv:2208.03761v2`, `thesis.tex`, Appendix B, Proposition 3)

- **Source Location**: `arXiv:2208.03761v2` (`thesis.tex`), Appendix B, Proposition 3 and its
  derivation.
- **Source Statement**: Proposition 3 writes the large-bias limit as
  $$\lim_{\beta \to \infty} \ddot{k}_{\mathrm{NTK}}(\mathbf{x}, \mathbf{z}; 1, \beta)
    = 2 - \frac{\arccos(\lambda^{(0)})}{\pi}.$$
- **Mathematical Comparison**: In the proof of Proposition 3, the author computes the 1-hidden-layer
  ($L = 1$, total depth $D = L + 1 = 2$) unnormalized kernel
  $$\Theta^{(1)}(\mathbf{x}, \mathbf{z}; \beta)
    = (\Sigma^{(0)}(\mathbf{x}, \mathbf{z}) + \beta^2)\,\dot{\Sigma}^{(1)}(\mathbf{x}, \mathbf{z})
      + \Sigma^{(1)}(\mathbf{x}, \mathbf{z}) + \beta^2,$$
  for which $\lim_{\beta \to \infty} (\beta^2 + 1)^{-1}\Theta^{(1)}(\mathbf{x}, \mathbf{z}; \beta)
  = \dot{\Sigma}^{(1)}(\mathbf{x}, \mathbf{z}) + 1 = 2 - \arccos(\lambda^{(0)})/\pi$. Because
  Definition 8.2 and Eq. (4.13) define the normalized NTK at $L$ hidden layers ($D = L + 1$) with the
  prefactor $\frac{1}{(L + 1)(\beta^2 + 1)}$, the normalized 1-hidden-layer kernel ($L = 1$, $D = 2$)
  includes an additional factor of $\frac{1}{L + 1} = \frac{1}{2}$:
  $$\lim_{\beta \to \infty} \ddot{k}_{\mathrm{NTK}}(\mathbf{x}, \mathbf{z}; 2, \beta)
    = \frac{1}{2}\left(2 - \frac{\arccos(\lambda^{(0)})}{\pi}\right),$$
  while for $L = 0$ ($D = 1$, zero hidden layers),
  $\Theta^{(0)}(\mathbf{x}, \mathbf{z}; \beta) = \Sigma^{(0)}(\mathbf{x}, \mathbf{z}) + \beta^2$ and
  $\lim_{\beta \to \infty} \ddot{k}_{\mathrm{NTK}}(\mathbf{x}, \mathbf{z}; 1, \beta) = 1$.
- **Formalization in `Papers/arxiv_2208_03761/Kernels.lean`**:
  - Unnormalized $L = 1$ limit (`tendsto_ntkTheta_one_div_sq_add_one_atTop`), normalized $L = 1$
    ($D = 2$) limit (`tendsto_normalizedNTK_one_hidden_atTop`), normalized $L = 0$ ($D = 1$) limit
    (`tendsto_normalizedNTK_zero_hidden_atTop`), and general depth-$L$ limit
    (`tendsto_normalizedNTK_atTop`).
  - Counterexample (`exists_normalizedNTK_limit_ne_two_sub_arccos_div_pi`): for
    $\mathbf{x} = (1, 0), \mathbf{z} = (0, 1) \in \mathbb{S}^1$,
    $2 - \arccos(\lambda^{(0)}(\mathbf{x}, \mathbf{z}))/\pi = 3/2$, whereas the normalized NTK limits
    as $\beta \to \infty$ are $1 \neq 3/2$ at $L = 0$ ($D = 1$) and $3/4 \neq 3/2$ at $L = 1$ ($D = 2$).

---

### 5. Representer Theorem Regularization Strictness and KRR Specialization (`arXiv:2208.03761v2`, `thesis.tex`, Chapter 3, Section 3.3, Theorem 6.1)

- **Source Location**: `arXiv:2208.03761v2` (`thesis.tex`), Chapter 3, Section 3.3 (*Representer
  Theorem*), Theorem 6.1 and the subsequent KRR discussion.
- **Source Statement**: Theorem 6.1 allows $\lambda \ge 0$ while stating that the minimizer
  $f_{\mathrm{opt}} \in \mathcal{H}_k$ of $\sum_{i=1}^n L(y_i, f(\mathbf{x}_i)) + \lambda \|f\|_k^2$
  is represented pointwise as $f_{\mathrm{opt}}(\mathbf{x}) = \sum_{i=1}^n \alpha_i k(\mathbf{x}, \mathbf{x}_i)$
  with $\bm{\alpha} = (K_{XX} + n\lambda I_n)^{-1}\mathbf{y}$.
- **Mathematical Comparison**:
  - When $\lambda = 0$, the penalty term vanishes, so any function $f \in \mathcal{H}_k$ agreeing
    with $f_{\mathrm{opt}}$ on the sample $\{\mathbf{x}_i\}_{i=1}^n$ (including functions with a
    nonzero component orthogonal to $\mathrm{span}\{k(\cdot, \mathbf{x}_i)\}_{i=1}^n$) achieves the
    same objective value; strict positivity $\lambda > 0$ is needed to conclude that every global
    minimizer lies in the sample span, whereas $\lambda \ge 0$ only guarantees that orthogonal
    projection onto the sample span does not increase the objective.
  - Moreover, the closed-form solution $\bm{\alpha} = (K_{XX} + n\lambda I_n)^{-1}\mathbf{y}$
    corresponds specifically to the normalized squared-error KRR objective
    $\frac{1}{n}\sum_{i=1}^n (y_i - f(\mathbf{x}_i))^2 + \lambda \|f\|_{\mathcal{H}_k}^2$ with
    $\lambda > 0$ (which guarantees strict positive definiteness of $K_{XX} + n\lambda I_n$), rather
    than an arbitrary loss function $L$.
- **Formalization in `Papers/arxiv_2208_03761/ReproducingKernel.lean`**:
  - `ermObjective_sampleProj_le` handles all $\lambda \ge 0$ and general loss $L$, proving that the
    orthogonal projection onto the sample span never increases `ermObjective` and admits a finite
    kernel expansion.
  - `representer_theorem_minimizer` requires $0 < \lambda$ for general loss $L$ and proves that
    every global minimizer lies in the sample span and admits a finite kernel expansion.
  - `krr_unique_minimizer_eq_krrSolution` proves for the normalized squared-error KRR objective
    `scalarKrrObjective` with $0 < \lambda$ and `[Nonempty n]` that
    $K_{\cdot X}(K_{XX} + n\lambda I_n)^{-1}\mathbf{y}$ is the unique global minimizer.

---

### 6. Additive White-Noise Covariance Bilinearity (`arXiv:2208.03761v2`, `thesis.tex`, Chapter 5, Section 5.1, Eq. (5.7))

- **Source Location**: `arXiv:2208.03761v2` (`thesis.tex`), Chapter 5, Section 5.1 (*Setup*),
  Equation (5.7).
- **Source Statement**: The intermediate expansion of
  $\mathrm{cov}(f(\mathbf{s}) + \epsilon(\mathbf{s}), f(\mathbf{t}) + \epsilon(\mathbf{t}))$ repeats
  some cross-terms before concluding $k(\mathbf{s}, \mathbf{t}) + \sigma^2 \delta_{\mathbf{s} = \mathbf{t}}$.
- **Mathematical Comparison**: Standard four-term bilinearity of covariance under
  $\mathrm{cov}(f(\mathbf{s}), \epsilon(\mathbf{t})) = 0$ directly yields the stated identity
  $\mathrm{cov}(f(\mathbf{s}) + \epsilon(\mathbf{s}), f(\mathbf{t}) + \epsilon(\mathbf{t})) =
  k(\mathbf{s}, \mathbf{t}) + \sigma^2 \delta_{\mathbf{s} = \mathbf{t}}$, formalized in
  `covariance_add_whiteNoise_eq` in `Papers/arxiv_2208_03761/Experiments.lean`.

## Source & Attribution

- **Title**: *An Empirical Analysis of the Laplace and Neural Tangent Kernels*
- **Author(s)**: Ronaldas Paulius Lencevičius
- **Copyright**: Copyright © 2022 Ronaldas Paulius Lencevičius (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.03761 (`arXiv:2208.03761v2`); California State University's ScholarWorks, Summer (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

This directory contains a Lean 4 formalization of the mathematical definitions, propositions,
theorems, and analytical identities in Ronaldas Paulius Lencevičius, *"An Empirical Analysis of the
Laplace and Neural Tangent Kernels"* (`arXiv:2208.03761v2`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2208_03761`:

- **Mathematical theory (Chapters 2–4 & Appendices A–B)**: All definitions, propositions, theorems,
  closed-form regression formulas, kernel limits, derivatives, asymptotics, and analytical matching
  identities are formalized and proved under standard Lean axioms.
- **Empirical chapters (Chapters 5–6)**: All mathematical data transformations (unit-sphere
  projection and variable rescaling), objective functionals, Gaussian process scaling and
  white-noise covariance identities, synthetic benchmark surfaces (the 2D parametric curve, Ackley,
  Franke, Welch nonpolynomial, and Friedman 1–3 functions), the coefficient of determination $R^2$,
  and the forest-fire response transformation $y \mapsto \ln(y + 1)$ are formalized together with
  their structural properties. Numerical Monte Carlo simulations, Nelder–Mead optimization traces,
  and empirical UCI/Kaggle dataset tables reported in Chapters 5–6 are empirical computational
  experiments rather than mathematical theorems and are outside the scope of deductive formalization.
- **Source discrepancies and formalization refinements**: Minor formula discrepancies in the compiled
  text (the exponent denominator in Eq. (4.5), the unit-sphere requirement for unit diagonal
  normalization in Eq. (4.13), a missing derivative dot on the leading product factor in Appendix A,
  Proposition 2, the depth normalization prefactor in Appendix B, Proposition 3, and the
  $\lambda > 0$ / squared-error KRR split for Theorem 6.1) are documented in
  `## Formalization Notes` alongside their amended theorems and compiling counterexamples.

---

## Section-to-Module Mapping

| Source Chapter / Section (`arXiv:2208.03761v2`, `thesis.tex`) | Lean 4 Module | Key Formalized Declarations (`namespace Papers.arxiv_2208_03761`) |
|:--- |:--- |:--- |
| **Chapter 2, Section 2.1**: Data Fitting Problem (Eqs. (2.1)–(2.7)) | `Papers/arxiv_2208_03761/Regression.lean` | `absErrorLoss`, `sqErrorLoss`, `empiricalLoss`, `linearModel`, `penalizedEmpiricalLoss`, `ridgePenalty`, `lassoPenalty` |
| **Chapter 2, Section 2.2**: Gaussian Processes (Definitions 2.1–2.2, Theorem 2.1, Eqs. (2.8)–(2.12)) | `Papers/arxiv_2208_03761/Regression.lean` | `gpKernelQuadForm`, `gpKernelMatrix`, `IsPositiveDefiniteKernel`, `IsGaussianProcessWithMeanCov`, `exists_gaussianProcess_of_isPositiveDefiniteKernel`, `gpTrainCovMatrix`, `gpTestCovMatrix`, `gpTrainTestCovMatrix`, `gpTestTrainCovMatrix`, `gpNoisyTrainMatrix`, `gpJointPriorCovMatrix`, `gpPosteriorMean`, `gpPosteriorMeanFn`, `gpPosteriorCov`, `IsPositiveDefiniteKernel.posSemidef_gpPosteriorCov` |
| **Chapter 2, Section 2.3**: Neural Networks (Definitions 3.1–3.2, Eqs. (2.13)–(2.17)) | `Papers/arxiv_2208_03761/Regression.lean` | `neuron`, `MLPLayerParams`, `mlpLayerForward`, `mlpHiddenEval`, `mlpOutputEval`, `mlpEval`, `relu`, `singleLayerGPCovUnscaled`, `singleLayerGPCov`, `IsPositiveDefiniteKernel.singleLayerGPCov`, `exists_gaussianProcess_singleLayerGPCov` |
| **Chapter 3, Section 3.1**: Reproducing Kernels (Definitions 4.1–4.2, Theorem 4.1, Eqs. (3.1)–(3.5)) | `Papers/arxiv_2208_03761/ReproducingKernel.lean` | `scalarReproducingKernel`, `scalarKernelSection`, `mooreAronszajn_exists_rkhs`, `mooreAronszajn_unique_rkhs`, `mooreAronszajn_function_set_and_norm_eq`, `kernelFiniteSum`, `preHilbertSubmodule`, `inner_kernelFiniteSum`, `norm_sq_kernelFiniteSum_eq_dotProduct`, `topologicalClosure_preHilbertSubmodule` |
| **Chapter 3, Section 3.2**: Mercer Representation (Theorems 5.1–5.2, Eqs. (3.6)–(3.10)) | `Papers/arxiv_2208_03761/ReproducingKernel.lean` | `mercerIntegralOperator`, `isCompactOperator_mercerIntegralOperator`, `isSelfAdjoint_mercerIntegralOperator`, `isPositive_mercerIntegralOperator`, `mercerIntegralOperator_spectral_expansion`, `mercerSeriesEval`, `mercer_theorem`, `mercer_rkhs_representation` |
| **Chapter 3, Section 3.3**: Representer Theorem (Theorem 6.1, Proposition 1, Eqs. (3.11)–(3.15)) | `Papers/arxiv_2208_03761/ReproducingKernel.lean` | `ermObjective`, `ermObjective_sampleProj_le`, `representer_theorem_minimizer`, `kernelGramMatrix`, `krrAlpha`, `krrSolution`, `scalarKrrObjective`, `krr_unique_minimizer_eq_krrSolution`, `gpPosteriorMeanPredictor`, `gpPosteriorMeanPredictor_eq_krrSolution_of_eq`, `gpPosteriorMeanPredictor_eq_krr_minimizer` |
| **Chapter 4, Section 4.1**: Matérn Class of Kernels (Definition 7.1, Eqs. (4.3)–(4.5)) | `Papers/arxiv_2208_03761/Kernels.lean` | `maternKernel`, `gaussianKernel`, `tendsto_maternProfile_atTop`, `tendsto_maternKernel_atTop_gaussianKernel`, `laplaceKernel`, `laplaceKernelSqScale`, `maternProfile_one_half`, `maternKernel_one_half_eq_laplaceKernel`, `laplaceKernel_eq_laplaceKernelSqScale_iff`, `exists_maternKernel_one_half_ne_laplaceKernelSqScale` |
| **Chapter 4, Section 4.2**: Neural Tangent Kernel (Definitions 8.1–8.2, Eqs. (4.6)–(4.14)) | `Papers/arxiv_2208_03761/Kernels.lean` | `unitSphere`, `finiteNTK`, `posSemidef_finiteNTK`, `finiteNTKMatrix`, `arcCosine0`, `arcCosine1`, `ntkSigma`, `ntkCosNorm`, `abs_ntkCosNorm_le_one`, `ntkDotSigma`, `ntkTheta`, `infiniteNTK`, `normalizedNTK`, `normalizedNTK_self_of_mem_unitSphere`, `normalizedNTK_self_eq_one_iff`, `exists_normalizedNTK_self_ne_one` |
| **Chapter 4, Section 4.3**: RKHS Inclusion (Theorem 9.1, Eq. (4.15)) | `Papers/arxiv_2208_03761/ReproducingKernel.lean` | `rkhs_subset_inclusion_iff_exists_posSemidef`, `rkhs_function_subset_iff_exists_posSemidef` |
| **Chapter 4, Section 4.4**: Equivalence of the Laplace and Neural Tangent Kernels (Eqs. (4.16)–(4.18), Algorithm 10.1) | `Papers/arxiv_2208_03761/Kernels.lean` | `matchedLengthScale`, `kernelAbsDiff`, `matchedLengthScale_pos`, `laplaceKernel_eq_normalizedNTK_iff`, `kernelAbsDiff_eq_zero_iff`, `kernelAbsDiff_matchedLengthScale`, `not_exists_single_laplace_lengthScale_eq_normalizedNTK_zero`, `matchedLengthScaleSampleMean`, `matchedLengthScaleSampleVar`, `matchedLengthScaleSampleVar_eq_zero_iff` |
| **Chapters 5 & 6**: Synthetic and Real-World Experiments (Eqs. (5.1)–(5.8), Tables 5.1 & 5.4, Algorithms 11.1–11.2) | `Papers/arxiv_2208_03761/Experiments.lean` | `sphereNormalize`, `sphereNormalize_mem_unitSphere`, `variableRescale`, `vectorRescale`, `exists_rescaled_unitSphere_notMem_unitSphere`, `posteriorMeanMatchL2`, `covariance_sqrt_mul_eq`, `whiteNoiseKernel`, `posSemidef_whiteNoiseKernel`, `covariance_add_whiteNoise_eq`, `parametricCurve`, `sphereNormalize_parametricCurve`, `ackley2D`, `franke2D`, `welchNonpoly2D`, `friedman1`, `friedman2`, `friedman3`, `coeffOfDetermination`, `fireAreaLogTransform`, `fireAreaLogInverse` |
| **Appendix A**: Neural Tangent Kernel Gradient with respect to $\beta$ (Proposition 2) | `Papers/arxiv_2208_03761/Kernels.lean` | `ntkDotSigmaCoeff`, `ntkTheta_eq_add_mul_ntkDotSigmaCoeff`, `hasDerivAt_ntkTheta_beta`, `deriv_ntkTheta_beta`, `ntkDotSigmaCoeff_eq_prod_mul_one_add_sum_inv`, `hasDerivAt_ntkTheta_beta_factored`, `exists_deriv_ntkTheta_ne_printed_sigma_prod`, `hasDerivAt_normalizedNTK_beta`, `deriv_normalizedNTK_beta` |
| **Appendix B**: Asymptotics of $\beta$ (Proposition 3) | `Papers/arxiv_2208_03761/Kernels.lean` | `tendsto_ntkTheta_div_sq_add_one_atTop`, `tendsto_normalizedNTK_atTop`, `tendsto_ntkTheta_one_div_sq_add_one_atTop`, `tendsto_normalizedNTK_one_hidden_atTop`, `tendsto_normalizedNTK_zero_hidden_atTop`, `exists_normalizedNTK_limit_ne_two_sub_arccos_div_pi` |
