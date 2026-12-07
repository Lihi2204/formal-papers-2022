# A Bayesian Approach to CT Reconstruction with Uncertain Geometry

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of the mathematical model, conditional posterior distributions, randomize-then-optimize (RTO) and FISTA reconstruction algorithms, and hierarchical Metropolis-within-Gibbs Markov kernel theory from Pedersen, Jørgensen, and Andersen (`arXiv:2203.01045v1`).

## Formalization Notes

The notes below record minor typographical and statement discrepancies identified in the compiled LaTeX source of Frederik H. Pedersen, Jakob S. Jørgensen, and Martin S. Andersen, *A Bayesian Approach to CT Reconstruction with Uncertain Geometry* (`arXiv:2203.01045v1`, `main.tex`).

### 1. Conditional Hyperparameter Display under the Implicit Nonnegativity Prior

- **Source location**: `main.tex`, Section 4.1 (*Conditional distributions*), lines 171–176, Equation (10) (`arXiv:2203.01045v1`).
- **Source statement**: Following Bardsley and Fox (2012) and Bardsley and Hansen (2020), the paper writes the conditional distribution for the prior precision hyperparameter $\delta$ given a nonnegative reconstruction $x \in \mathbb{R}^n$ with $\bar{n}$ nonzero entries as
  $$\pi(\delta \mid x, b) = \delta^{\bar{n}/2 + \alpha_{\delta} - 1} \exp\!\left(-\delta\!\left(\frac{1}{2}\|x\|_{\Sigma_x^{-1}} + \beta_x\right)\right).$$
- **Note**: Comparing Eq. (10) against the unconstrained conjugate Gamma conditional in Section 4.1 (Eq. (5b), lines 139 and 146) and against Bardsley and Hansen (2020, *SIAM J. Sci. Comput.* 42, pp. 1269–1288), three typographical slips appear in the displayed formula:
  1. **Unnormalized kernel written with `$=$` instead of `$\propto$`**: Without the Gamma normalizing constant $\frac{(\frac{1}{2}\|x\|_{\Sigma_x^{-1}}^2 + \beta_\delta)^{\bar{n}/2 + \alpha_\delta}}{\Gamma(\bar{n}/2 + \alpha_\delta)}$, the right-hand side does not integrate to $1$ on $(0, \infty)$. Under the paper's Section 5.1 standing parameter values ($\Sigma_x = I_n$, $\alpha_\delta = 1$, $\beta_\delta = 10^{-4}$, line 253), evaluating at $x = 0$ ($\bar{n} = 0$) gives $\int_0^\infty \delta^{1 - 1} \exp(-10^{-4}\delta)\,d\delta = 10000 \neq 1$.
  2. **Missing exponent `$2$` on `$\|x\|_{\Sigma_x^{-1}}$`**: Line 129 defines $\|x\|_{\Sigma_x^{-1}}^2 = x^T \Sigma_x^{-1} x$, and Gaussian-Gamma conjugacy on the $\bar{n}$-dimensional active face $\{x \ge 0 : x_i > 0 \text{ for } i \in S\}$ contributes the quadratic form $\frac{1}{2}\|x\|_{\Sigma_x^{-1}}^2$ to the Gamma rate parameter rather than the unsquared norm $\frac{1}{2}\|x\|_{\Sigma_x^{-1}}$. In particular, on strictly positive interior reconstructions $x \in (0, \infty)^n$ where $\bar{n} = n$ and no boundary truncation is active, the conditional rate must agree with Eq. (5b) ($\frac{1}{2}\|x\|_{\Sigma_x^{-1}}^2 + \beta_\delta$). Under Section 5.1 parameters ($\Sigma_x = I_1$, $\alpha_\delta = 1$, $\beta_\delta = 10^{-4}$) at the interior vector $x = (2) \in (0, \infty)^1$ ($\bar{n} = 1$), the unsquared rate $1 + 10^{-4}$ differs strictly from the conjugate rate $2 + 10^{-4}$ and yields a distinct Gamma distribution.
  3. **Hyperprior rate subscript $\beta_x$ for $\beta_\delta$**: Section 3.2 (line 115) introduces the conjugate hyperprior $\delta \sim \mathrm{Gamma}(\alpha_\delta, \beta_\delta)$ with shape $\alpha_\delta > 0$ and inverse scale (rate) $\beta_\delta > 0$; $\beta_x$ in line 174 is a subscript slip for $\beta_\delta$ (similarly, the input header of Algorithm 2 on line 215 writes $\gamma_\lambda, \gamma_\delta$ where lines 115, 219, and 220 use $\alpha_\lambda, \alpha_\delta$).
- **Lean counterexample witnesses** (`Papers/arxiv_2203_01045/BayesianModel.lean`):
  - `Papers.arxiv_2203_01045.integral_deltaNonnegKernel_zero_eq_ten_thousand`: proves under Section 5.1 parameters ($\alpha_\delta = 1$, $\beta_\delta = 10^{-4}$) at $x = 0$ that $\int_{(0, \infty)} \delta^{0/2 + 1 - 1} \exp(-\delta(\frac{1}{2}\cdot 0 + 10^{-4}))\,d\delta = 10000 \neq 1$.
  - `Papers.arxiv_2203_01045.deltaNonnegUnsquaredRate_ne_deltaCondRate` and `Papers.arxiv_2203_01045.gammaMeasure_deltaNonnegUnsquaredRate_ne_deltaNonnegCondMeasure`: prove on `EuclideanSpace ℝ (Fin 1)` at the strictly positive interior point $x = (2)$ ($\bar{n} = 1$, $\Sigma_x = 1$, $\alpha_\delta = 1$, $\beta_\delta = 10^{-4}$) that $\frac{1}{2}\|x\|_{\Sigma_x^{-1}} + \beta_\delta \neq \frac{1}{2}\|x\|_{\Sigma_x^{-1}}^2 + \beta_\delta$ and the resulting `gammaMeasure` distributions are unequal.
- **Repaired formalization** (`Papers/arxiv_2203_01045/BayesianModel.lean`):
  - `Papers.arxiv_2203_01045.deltaNonnegCondMeasure`, `Papers.arxiv_2203_01045.isProbabilityMeasure_deltaNonnegCondMeasure`, and `Papers.arxiv_2203_01045.deltaNonnegCondMeasure_eq_deltaCondMeasure`: formalize the normalized conditional distribution $\delta \mid x, b \sim \mathrm{Gamma}\!\left(\frac{\bar{n}}{2} + \alpha_\delta,\; \frac{1}{2}\|x\|_{\Sigma_x^{-1}}^2 + \beta_\delta\right)$, verify that it is a valid probability measure for all positive-definite $\Sigma_x$ and $\alpha_\delta, \beta_\delta > 0$, and prove that it coincides with the unconstrained conditional `deltaCondMeasure` whenever $x$ has no zero entries ($\bar{n} = n$).

## Source & Attribution

- **Title**: *A Bayesian Approach to CT Reconstruction with Uncertain Geometry*
- **Author(s)**: Frederik H. Pedersen, Jakob S. Jørgensen, and Martin S. Andersen
- **Source**: https://arxiv.org/abs/2203.01045 (`arXiv:2203.01045v1`, `main.tex`)
- **Copyright**: Copyright © 2022 Frederik H. Pedersen, Jakob S. Jørgensen, and Martin S. Andersen.
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/, https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The source work and this formalization are provided without warranties of any kind (see Section 5 of CC BY 4.0).
- **Modifications**: These Lean 4 modules, and `README.md` constitute an AI-generated mathematical formalization adapted from the source preprint. No endorsement by the original authors is implied.

## Scope

- **Mathematical scope**: Covers all formalizable definitions, algebraic and geometric identities, variational optimality and FISTA convergence theorems, hierarchical Bayes factorization, posterior properness, full conditional laws, Randomize-Then-Optimize measure identities, Metropolis–Hastings detailed balance and total-variation ergodicity, four-block Metropolis-within-Gibbs stationarity, truncated-FISTA non-stationarity, projection-count complexity, and an end-to-end $2 \times 2$ misaligned fan-beam benchmark instantiated with the SparseBeads distances ($R_{\mathrm{src}} = 122$, $R_{\mathrm{det}} = 1400$) and Section 5.1 hyperpriors. Empirical ASTRA tomographic reconstructions and numerical MCMC trace plots on the physical $2520 \times 2000$ SparseBeads datasets (`B3L1`, `Low_B3L1`, and the fast-scan subset) are experimental computations outside the scope of formal proof.

## Module Architecture (`Papers/arxiv_2203_01045/`)

- **`FanBeamGeometry.lean`** (Sections 2.1, 3.1, 4, and 5):
  - 2D fan-beam misalignment geometry (`sourceDetectorDist`, `fanAngle`, `fanBeamNormalAngle`, `fanBeamSignedOffset`, `fanBeamSourcePos`, `fanBeamDetectorPos`, `fanBeamMidlineFoot`), midline-detector orthogonality, origin-to-midline distance $|c|$, midline incidence characterization ($c = 0$), and exact ray-line incidence.
  - Planar Radon fan-beam X-ray transform (`fanBeamXRayTransform`), closed-form projection of shifted planar Gaussians (`shiftedPlanarGaussian`), discretized forward projection matrices (`fanBeamGaussianMatrix`), real-analyticity ($C^\omega$, hence $C^\infty$ smoothness) and measurability in $c$, strict non-affinity on the SparseBeads geometry (`not_affine_fanBeamGaussianMatrix_sparseBeads`), full-$360^\circ$ conjugate-ray symmetry at $c = 0$, and breakdown of antipodal symmetry on the fast-scan interval $[0^\circ, 210^\circ]$.
  - Nonnegative orthant cone and Euclidean projection (`ctNonnegOrthant`, `ctOrthantProj`, `ctNonnegIndicator`), Hilbert adjointness of forward and back projection (`inner_toEuclideanLin_eq_transpose`), nonnegative Tikhonov reconstruction (`tikhonovReconObj`, `tikhonovReconMinimizer`), uniqueness and KKT characterization for $\alpha > 0$, non-uniqueness at $\alpha = 0$, and $O(1 / (k + 2)^2)$ objective and iterate convergence of `tikhonovFistaIter`.
- **`JointPosterior.lean`** (Section 3.2):
  - Extended observation model (`extendedObs`, `hasLaw_extendedObs`), multivariate Gaussian likelihood (`gaussianLikelihoodPDF`, `gaussianLikelihoodPDF_eq`), and maximum-likelihood equivalence with nonlinear least squares (`isMaxOn_gaussianLikelihoodPDF_iff_isMinOn_sq`).
  - Weighted precision norm (`weightedNormSq`), Gaussian and conjugate Gamma priors/hyperpriors, unnormalized joint posterior kernel (`posteriorKernel`), exact Bayes proportionality (`jointBayesDensity_eq_priorNormConst_mul_posteriorKernel`), integrability (`integrable_posteriorKernel`), finite positive partition constant (`posteriorPartitionZ`), and proper normalized joint posterior probability measure (`posteriorMeasure`).
- **`BayesianModel.lean`** (Sections 4.1, 5.1, and 5.2):
  - Conditional posterior distributions for $\lambda$ (`lambdaCondMeasure`, including Section 5.2 strict mean decrease under higher residual noise), $\delta$ (`deltaCondMeasure`), $x$ (`xCondPrecision`, `xCondCov`, `xCondMean`, `xCondMeasure` via completion of the square), and $c$ (`corCondUnnormDensity`, `corCondPartitionZ`, `corCondPDF`, `corCondMeasure`, unconditionally proper for any measurable $A_c$).
  - Normalized conditional distribution $\delta \mid x, b$ under the implicit nonnegativity prior (`deltaNonnegCondMeasure`, agreeing with `deltaCondMeasure` on full-support vectors) together with compiling counterexamples documenting the typographical discrepancies in Eq. (10).
  - Section 5.1 MAP equivalence (`isMaxOn_xCondPDF_iff_isMinOn_tikhonov`, `isMaxOn_posteriorKernel_x_iff_isMinOn_tikhonov`) identifying constrained posterior modes with nonnegative Tikhonov minimizers at $\alpha = \delta / \lambda$.
- **`StochasticOptimization.lean`** (Sections 3.2, 4.1, and 4.2):
  - Unconstrained stochastic regularized least-squares (`rtoObj`, `rtoSol`), exact quadratic excess identity, global uniqueness, and Bardsley's Randomize-Then-Optimize theorem proving that `rtoSol` pushed forward under independent standard Gaussian noise equals the Gaussian conditional posterior (`map_rtoSol_prod_stdGaussian`, `hasLaw_rtoSol`).
  - Nonnegativity-constrained RTO minimizer (`nonnegRtoSol`), KKT complementarity, Lipschitz noise stability (`lipschitzWith_nonnegRtoSol`), induced conditional measure (`nonnegRtoMeasure`), exact interior/boundary probability-transport geometry (`nonnegRtoMeasure_eq_multivariateGaussian_of_subset_posOrthant`, `nonnegRtoMeasure_orthantBoundary_eq`), and 1D clamped Gaussian characterization (`nonnegRtoSol_fin_one_one`).
  - Warm-started FISTA trajectories (`rtoFistaIter`, `nonnegRtoFistaIter`) with $O(1 / (k + 2)^2)$ objective rates, $O(1 / (k + 2))$ strong-convexity iterate bounds, and asymptotic convergence.
- **`CorMetropolis.lean`** (Sections 4.2 and 5.1):
  - Gaussian random-walk proposal (`corProposalPDF`), exact partition-function cancellation in the Metropolis acceptance ratio (`corAcceptProb_eq_min_div_corCondUnnormDensity`, `corAcceptProb_eq_min_exp`), single-step and $k_{\mathrm{Metro}}$-step Markov kernels (`corMHKernel`, `corMHIterKernel`), detailed balance (`isReversible_corMHKernel`), stationarity (`invariant_corMHIterKernel`), and total-variation ergodicity from any initial offset (`tendsto_tvDist_corMHIterKernel_apply_zero`).
  - Exact four-block hierarchical Metropolis-within-Gibbs kernel (`exactHierarchicalMwGKernel = xGibbsKernel ∘ₖ corBlockMHKernel ∘ₖ deltaGibbsKernel ∘ₖ lambdaGibbsKernel`), blockwise and full-sweep invariance of `posteriorMeasure` (`invariant_exactHierarchicalMwGKernel`, `invariant_pow_exactHierarchicalMwGKernel`), and SparseBeads specialization (`sparseBeads_mwg_stationarity_and_ergodicity`).
- **`ProjectionComplexity.lean`** (Section 4.2):
  - Instrumented forward/back-projection operation counters (`ProjCounts`, `evalForwardProj`, `evalBackProj`) and instrumented Metropolis–Hastings (`mhCorStepInstrumented`, `mhCorLoopInstrumented`) and RTO-FISTA (`rtoGradInstrumented`, `rtoFistaStateInstrumented`, `nonnegRtoFistaStateInstrumented`) primitives with exact operation counts and functional equivalence to the uninstrumented operators.
- **`MetropolisWithinGibbs.lean`** (Sections 4.2 and 5):
  - Cross-module unification bridges connecting RTO, conditional Gaussian laws, and unique nonnegative Tikhonov MAP solutions.
  - Algorithm 2 truncated-FISTA realized-sequence recursions (`alg2FistaStep`, `alg2FistaChain`, `alg2NonnegFistaStep`, `alg2NonnegFistaChain`), nonnegativity invariance, $O(1 / (k_{\mathrm{FISTA}} + 2))$ warm-start error bounds, and asymptotic exactness.
  - Explicit proof of truncated-FISTA non-stationarity (`map_rtoFistaIter_one_ne_xCondMeasure` and `hasLaw_rtoFistaIter_one_not_xCondMeasure` for all interior step sizes $0 < \tau < 1/2$ on the 1D unit model, with equality at $\tau = 1/2$).
  - Forward/back-projection complexity (`totalEquivalentForwardProjections`, showing $2.5 k_{\mathrm{Gibbs}} k_{\mathrm{FISTA}}$ when $2 k_{\mathrm{Metro}} = k_{\mathrm{FISTA}}$), derived directly from instrumented chains (`alg2FistaChainInstrumented`, `alg2NonnegFistaChainInstrumented`) proved functionally identical to `alg2FistaChain` and `alg2NonnegFistaChain`, post-burn-in estimators (`postBurnInMean`, `postBurnInAlpha`), and the joint SparseBeads $2 \times 2$ fan-beam CT benchmark (`sparseBeads_fanBeam_bayesian_benchmark`).
- **`Alg2Kernels.lean`** (Section 4.2):
  - Fully coupled four-block Algorithm 2 hierarchical Metropolis-within-Gibbs Markov kernels (`xFistaGibbsKernel`, `alg2FistaKernel`, `deltaNonnegGibbsKernel` wiring the repaired Eq. (10) nonnegativity conditional `deltaNonnegCondMeasure`, `xNonnegFistaGibbsKernel`, `alg2NonnegFistaKernel`), `IsMarkovKernel` proofs for all sweeps, probability-$1$ invariance on `ctNonnegOrthant n` for $1 \le k_{\mathrm{FISTA}}$ and $\tau > 0$ (`alg2NonnegFistaKernel_nonnegOrthant`, `pow_alg2NonnegFistaKernel_nonnegOrthant`), and kernel-level non-stationarity (`not_invariant_xFistaGibbsKernel_one_one`).

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers
lake exe axioms --root Papers
```
