# Geometric Ergodicity of Gibbs Samplers for Bayesian Error-in-Variable Regression (`arXiv:2209.08301`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement and proof discrepancies identified in the compiled LaTeX source `main.tex` (`arXiv:2209.08301`) during formalization in Lean 4, together with the amended hypotheses/definitions used in the formalization and concrete counterexamples verified under standard Lean axioms in [`Errata.lean`](Papers/arxiv_2209_08301/Errata.lean).

### 1. Inverse-Wishart Degrees-of-Freedom Threshold (`main.tex:204`, Section 2)

- **Source statement**: Section 2 (`main.tex:204`) allows the hyperparameter $a_0 \in (0, \infty)$ when defining the general posterior $\pi_n(\mathcal{A}, \theta, \beta, \Sigma)$ in Eq. (5) and the Step 1 inverse-Wishart conditional $\Sigma_t \mid \mathcal{A}_{t-1}, \theta_{t-1}, \beta_{t-1} \sim \mathcal{W}^{-1}(n + a_0, B_{n,t})$, without imposing the $m \times m$ inverse-Wishart integrability threshold $n + a_0 > m - 1$ (whereas Section 1, `main.tex:160`, introduces $a_0 \ge m$ as a positive integer).
- **Discrepancy and repair**: When $n + a_0 \le m - 1$, the Step 1 inverse-Wishart conditional density is not integrable over the cone of $m \times m$ SPD matrices and the joint posterior normalizing constant diverges. The formalization adds the sharp condition `(ha₀ : (m : ℝ) - 1 < (n : ℝ) + P.a₀)` to posterior propriety, Markov-kernel construction, `theorem_ge`, and Corollaries 1–4.
- **Verified counterexamples**: `erratum1Regression` ($m = 3, n = 1, p = q = 1, a_0 = 1, B_0 = I_3, C_0 = I_6, D_0 = I_1$) satisfies `0 < a₀` and all SPD assumptions, yet:
  - `erratum1_step1_improper`: `step1Measure erratum1Regression x = 0` for every $x$, so `step1Kernel erratum1Regression` is not a Markov kernel.
  - `erratum1_posterior_improper`: `generalNormalizingConst erratum1Regression = ⊤`, so `generalPosterior erratum1Regression = 0` is not a probability measure.

### 2. Missing Inverse on $\Sigma_t$ in Corollary 4 Step 3 Covariance (`main.tex:1019`, Section 2.2)

- **Source statement**: In Section 2.2 Step 3 of the classical `(X, Y)` error model (`main.tex:1019`), the conditional covariance is printed as
  $$K'''_{n, i, t} = \left(\mathcal{B}_t \Sigma_t \mathcal{B}_t^{\mathsf{T}} + V_i^{-1} + K_i^{-1}\right)^{-1},$$
  omitting the inverse on $\Sigma_t$, whereas the accompanying mean $k'''_{n, i, t}$ (`main.tex:1023`) and the general Step 3 formula (`main.tex:280`) use $\mathcal{B}_t \Sigma_t^{-1} \mathcal{B}_t^{\mathsf{T}}$.
- **Discrepancy and repair**: The true full conditional of $\mathcal{A}_{i,t}$ requires precision $\mathcal{B}_t \Sigma_t^{-1} \mathcal{B}_t^{\mathsf{T}} + V_i^{-1} + K_i^{-1}$. The formalization uses $\Sigma_t^{-1}$ in `classicalXYStep3Cov`, matching the general model embedding and invariance proof.
- **Counterexample**: `erratum2_classicalXYStep3Cov_literal_ne` (with `erratum2Regression` at $m = n = p = q = 1$, $\Sigma = 2 I_1$, $\mathcal{B} = V_0 = K_0 = I_1$) proves that the literal formula `classicalXYStep3CovLiteral` yields $\frac{1}{4} I_1$ instead of `classicalXYStep3Cov = (2 / 5 : ℝ) • 1`, producing distinct Gaussian conditional distributions.

### 3. Section 2.2 Step 2 Dimension and Kronecker Coordinate Permutation (`main.tex:899, 1001, 258`)

- **Source statements**:
  1. In both models of Section 2.2 (`main.tex:899, 1001`), the Step 2 update for $(\nu_t, \theta_t, \beta_t)^{\mathsf{T}} \mid \mathcal{A}_{t-1}, \Sigma_t$ is written as $N_{p+q}(j'_{n,t}, J'_{n,t})$, even though $\nu_t = \mathrm{vec}(\mathcal{V}_t) \in \mathbb{R}^{mn}$, $\theta_t \in \mathbb{R}^{mq}$, $\beta_t \in \mathbb{R}^{mp}$, and $J'_{n,t} \in \mathbb{R}^{m(n+q+p) \times m(n+q+p)}$.
  2. In Section 2 (`main.tex:258, 265`), under column-stacking vectorization $\theta = \mathrm{vec}(\Theta) \in \mathbb{R}^{mq}$ and $\beta = \mathrm{vec}(\mathcal{B}) \in \mathbb{R}^{mp}$ (`main.tex:116, 205`), stacking $(\theta, \beta)^{\mathsf{T}}$ puts all entries of $\Theta$ before all entries of $\mathcal{B}$, whereas $\Sigma_t^{-1} \otimes [M, \mathcal{A}_{t-1}]^{\mathsf{T}}[M, \mathcal{A}_{t-1}]$ indexes $\mathrm{vec}([\Theta, \mathcal{B}])$ by columns across $k \in \{1, \dots, m\}$ first.
- **Discrepancy and repair**: Step 2 uses the true dimension $m(n + q + p)$ (`XYThetaBetaIndex m n q p`) in Section 2.2, and `step2Gram`/`step2Rhs` (as well as `xyStep2Cov`/`xyStep2Mean`) conjugate the Kronecker product by the coordinate permutation `vecStackEquiv` (respectively `xyStackEquiv`) so that the Gaussian precision and linear term match the likelihood quadratic form.
- **Verified witnesses**:
  - `erratum3_xyStep2_dim`: establishes `Fintype.card (XYThetaBetaIndex m n q p) = m * (n + q + p)`, strictly exceeding `p + q` whenever $1 \le m$ and $1 \le n$ (and giving $3 \ne 2$ at $m = n = p = q = 1$).
  - `erratum3_step2_kronecker_perm`: at $m = 2, n = p = q = 1, a_0 = 2$ with $M = 1, \mathcal{A} = 2 I_1, \Sigma = I_2$, the true likelihood quadratic form and the conjugated `step2Gram` quadratic form both equal $9$, whereas evaluating the unpermuted Kronecker precision directly in stacked $(\theta, \beta)^{\mathsf{T}}$ coordinates yields $2 \ne 9$.

### 4. Proof of Theorem 1: Residual Transposition and Wishart Second-Moment Factor (`main.tex:642, 649, 654`)

- **Source statements**: In the proof of Theorem 1 (`main.tex:642, 649, 654`), the second-moment bound for $\Sigma^{-1}$:
  1. Writes the Step 1 scale inside $\mathrm{tr}[(\dots)^{-1}]^2$ and $\mathrm{tr}[(\dots)^{-2}]$ as $(R - M\Theta_0 - \mathcal{A}_0\mathcal{B}_0)(R - M\Theta_0 - \mathcal{A}_0\mathcal{B}_0)^{\mathsf{T}} + B_0$ rather than $E^{\mathsf{T}} E + B_0$ ($E = R - M\Theta_0 - \mathcal{A}_0\mathcal{B}_0$).
  2. Bounds $\nu\,\mathrm{tr}(S^{-1})^2 + \nu(\nu + 1)\,\mathrm{tr}(S^{-2})$ ($\nu = n + a_0$) by $\nu(\nu + 1)\,\mathrm{tr}(B_0^{-1})^2$, omitting the first term $\nu\,\mathrm{tr}(S^{-1})^2$.
- **Discrepancy and repair**: When $n \ne m$, $E E^{\mathsf{T}}$ is $n \times n$ rather than $m \times m$ and cannot be added to $B_0 \in \mathbb{R}^{m \times m}$; even when $n = m$, $E E^{\mathsf{T}} + B_0 \ne E^{\mathsf{T}} E + B_0$ in general. Moreover, because $\mathrm{tr}(S^{-2}) \le \mathrm{tr}(S^{-1})^2$ for SPD $S$, the full second moment $\nu\,\mathrm{tr}(S^{-1})^2 + \nu(\nu + 1)\,\mathrm{tr}(S^{-2})$ is bounded uniformly in $S \ge B_0 > 0$ by $\nu(\nu + 2)\,\mathrm{tr}(B_0^{-1})^2$ rather than $\nu(\nu + 1)\,\mathrm{tr}(B_0^{-1})^2$ (which leaves the qualitative drift conclusion in Theorem 1 intact).
- **Verified counterexamples**:
  - `erratum4_transpose_mismatch`: on a concrete `GeneralEIVRegression 2 2 1 1` instance ($n = m = 2, a_0 = 2, B_0 = I_2, C_0 = I_2, D_0 = I_1, R = e_0 e_1^{\mathsf{T}}, M = 0$) satisfying all standing hypotheses, $E = \text{generalResidual } P\ 0\ 0$ satisfies $E E^{\mathsf{T}} + B_0 \ne E^{\mathsf{T}} E + B_0$.
  - `erratum4_wishart_second_moment_coeff`: with `erratum4Regression` ($m = 2, n = 1, a_0 = 2, \nu = 3, B_0 = \mathrm{diag}(1, 10)$) at $(\mathcal{A}, \theta, \beta) = (0, 0)$, the Step 1 scale equals $B_0$ and the exact Wishart second-moment trace expectation ($15.75$) strictly exceeds $\nu(\nu + 1)\,\mathrm{tr}(B_0^{-1})^2 = 14.52$ (while obeying the amended bound $\nu(\nu + 2)\,\mathrm{tr}(B_0^{-1})^2 = 18.15$).

## Source & Attribution

- **Title**: *Geometric ergodicity of Gibbs samplers for Bayesian error-in-variable regression*
- **Author(s)**: Austin Brown
- **Copyright**: Copyright © 2022 Austin Brown (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.08301 (`arXiv:2209.08301v2`); arXiv math.ST (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source version**: `main.tex` (`arXiv:2209.08301`, submitted 2022-09-17, updated 2023-04-20).
- **Scope**: Formalizes all mathematical constructions, theorems, and corollaries in **Sections 1–2** of `main.tex` (the general multivariate error-in-variables posterior, 3-variable deterministic scan Gibbs sampler, stationarity, Foster–Lyapunov drift condition, small-set Doeblin minorization, Theorem 1, and Corollaries 1–4), together with a non-diagonal `2 × 2` joint intended-domain witness and formalized counterexamples for four statement/proof discrepancies documented in `## Formalization Notes`.
- **Outside formal scope**: **Sections 3–5** (`Simulations`, `Real-data example: measurement error in astrophysics`, and `Conclusion and Future Directions`) consist of empirical MCMC simulations, batch-means/ESS plots, and a 46-galaxy astrophysics data analysis; they contain no mathematical theorems, propositions, lemmas, or corollaries.

## Main Results

| Source reference (`main.tex`) | Lean declaration (`Papers.arxiv_2209_08301`) | Summary |
|:--- |:--- |:--- |
| Eq. (5) (Sec. 2) | `generalPosterior`, `isProbabilityMeasure_generalPosterior` | Proper normalized posterior $\Pi_n$ under $(m : \mathbb{R}) - 1 < n + a_0$ and SPD scales |
| Gibbs sampler Steps 1–3 (Sec. 2) | `gibbsKernel`, `isMarkovKernel_gibbsKernel`, `invariant_gibbsKernel_generalPosterior` | Markov transition kernel and $\Pi_n$-stationarity of the 3-variable scan |
| Drift bound (Proof of Thm. 1) | `driftV`, `generalDriftBound`, `isHairerMattinglyDrift_gibbsKernel0` | Uniform one-step Foster–Lyapunov drift bound |
| Theorem 1 (Sec. 2) | `theorem_ge` | Uniqueness of $\Pi_n$, $\Pi_n$-integrability of $V$, and `weightedTVDist` / `tvDist` geometric ergodicity |
| Corollary 1 (Sec. 2.1, Berkson $X$) | `corollary1_berkson_x` | Posterior propriety, uniqueness, and geometric ergodicity for Berkson errors in $X$ |
| Corollary 2 (Sec. 2.1, Classical $X$) | `corollary2_classical_x` | Posterior propriety, uniqueness, and geometric ergodicity for classical errors in $X$ |
| Corollary 3 (Sec. 2.2, Berkson $X, Y$) | `corollary3_berkson_xy` | Posterior propriety, uniqueness, and geometric ergodicity for Berkson errors in $(X, Y)$ |
| Corollary 4 (Sec. 2.2, Classical $X, Y$) | `corollary4_classical_xy` | Posterior propriety, uniqueness, and geometric ergodicity for classical errors in $(X, Y)$ |
| Intended-domain check | `witness_intended_domain_jointly_valid` | Explicit $2 \times 2$ non-diagonal SPD witness satisfying Theorem 1 and Corollaries 1–4 |

## Module Map

### Paper Modules (`Papers.arxiv_2209_08301`)

- [`Papers/arxiv_2209_08301.lean`](Papers/arxiv_2209_08301/) — root export importing all submodules below.
- [`Papers/arxiv_2209_08301/GeneralModel.lean`](Papers/arxiv_2209_08301/GeneralModel.lean) — space `EIVSpace`, coordinate equivalences, `GeneralEIVRegression`, posterior density `generalUnnormalizedDensity`, propriety (`0 < Z < ⊤`), and probability measure `generalPosterior`.
- [`Papers/arxiv_2209_08301/GibbsKernel.lean`](Papers/arxiv_2209_08301/GibbsKernel.lean) — Step 1–3 conditional maps and kernels (`step1Kernel`, `step2Kernel`, `step3Kernel`), deterministic scan `gibbsKernel`, de-initialized `gibbsKernel0`, and transition density `gibbsTransitionDensity`.
- [`Papers/arxiv_2209_08301/PosteriorInvariance.lean`](Papers/arxiv_2209_08301/PosteriorInvariance.lean) — exact conditional density factorizations for Steps 1–3 and invariance `invariant_gibbsKernel_generalPosterior`.
- [`Papers/arxiv_2209_08301/DriftCondition.lean`](Papers/arxiv_2209_08301/DriftCondition.lean) — Lyapunov function `driftV`, ridge/Wishart expectation bounds, and `isHairerMattinglyDrift_gibbsKernel0`.
- [`Papers/arxiv_2209_08301/GeometricErgodicity.lean`](Papers/arxiv_2209_08301/GeometricErgodicity.lean) — small-set Doeblin minorization `isSmallSetDoeblinMinorized_gibbsKernel0` and main convergence theorem `theorem_ge`.
- [`Papers/arxiv_2209_08301/CorollariesX.lean`](Papers/arxiv_2209_08301/CorollariesX.lean) — equivalence-transfer infrastructure (`transfer_ge_equiv`) and Corollaries 1–2 (`corollary1_berkson_x`, `corollary2_classical_x`).
- [`Papers/arxiv_2209_08301/XYGibbs.lean`](Papers/arxiv_2209_08301/XYGibbs.lean) — volume-preserving coordinate equivalence `xySpaceEquiv` for `(A, V_lat, θ, β, Σ)`, block-diagonal inverse lemmas, and kernel conjugation `xy_gibbs_conjugation`.
- [`Papers/arxiv_2209_08301/CorollariesXY.lean`](Papers/arxiv_2209_08301/CorollariesXY.lean) — Corollaries 3–4 (`corollary3_berkson_xy`, `corollary4_classical_xy`) and joint non-degenerate `2 × 2` witness `witness_intended_domain_jointly_valid`.
- [`Papers/arxiv_2209_08301/Errata.lean`](Papers/arxiv_2209_08301/Errata.lean) — formalized counterexamples for the four source discrepancies in `## Formalization Notes`.

### Shared Reusable Library Modules (`PaperLib`)

- [`PaperLib/Analysis/Matrix/RidgeSpectral.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Matrix/RidgeSpectral.lean) — Euclidean spectral-norm, trace, and square-root congruence bounds for ridge-regularized Gram resolvents.
- [`PaperLib/Probability/MarkovChain/DeinitializingErgodicity.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/MarkovChain/DeinitializingErgodicity.lean) — exact affine-weight Hairer–Mattingly geometric ergodicity (`weightedTVDist` and `tvDist`) and Roberts–Rosenthal de-initializing reduction.
- [`PaperLib/Probability/RandomMatrix/WishartMoments.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/RandomMatrix/WishartMoments.lean) — Letac–Massam–Muirhead Wishart trace-of-square identity and Wishart / inverse-Wishart spectral operator-norm moment bounds.
