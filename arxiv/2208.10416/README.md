# Approximation Theory of Wavelet Frame Based Image Restoration (`arXiv:2208.10416v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A formalization in Lean 4 of Jian-Feng Cai, Jae Kyu Choi, and Jianbin Yang, *Approximation Theory of Wavelet Frame Based Image Restoration* (`arXiv:2208.10416v1`).

## Formalization Notes

This section records minor statement discrepancies and formalization notes encountered while formalizing Jian-Feng Cai, Jae Kyu Choi, and Jianbin Yang, *Approximation Theory of Wavelet Frame Based Image Restoration* (`arXiv:2208.10416v1`, `FrameApproximation_ArXiv.tex`).

### 1. Deterministic Hypothesis Space in Theorem 2.1

- **Source location**: `FrameApproximation_ArXiv.tex`, Eq. (2.16) and Theorem 2.1 (and Proposition 3.3).
- **Note**: In the paper, the hypothesis space $\mathscr{M}$ in Eq. (2.16) includes the $\boldsymbol{\Lambda}$-dependent data-fidelity constraint $\frac{1}{|\boldsymbol{\Lambda}|}\sum_{\mathbf{k}\in\boldsymbol{\Lambda}}|(\mathbf{A}\mathbf{u})[\mathbf{k}]-\mathbf{g}[\mathbf{k}]|^2 \le \eta^2$. Because $\mathscr{M}$ depends on the random sample set $\boldsymbol{\Lambda}$, its covering number $\mathcal{N}(\mathscr{M}, r)$ is itself random in $\boldsymbol{\Lambda}$ when applying the deterministic union bound of Proposition 3.3.
- **Formalization**:
  - `Papers.arxiv_2208_10416.theorem1_prob_bound_of_mem_set` states the bound cleanly for any deterministic superset $S \subseteq [0, M]^{\boldsymbol{\Omega}}$ containing the variational minimizer $\mathbf{u}^{\boldsymbol{\Lambda}}$.
  - This general bound is instantiated to the deterministic data-free hypothesis space `HypothesisSpaceNoData` (`Papers.arxiv_2208_10416.theorem1_prob_bound`, `Papers.arxiv_2208_10416.theorem1_prob_bound_exact`) and to the deterministic union over all $m$-subsets `HypothesisSpaceUnion` (`Papers.arxiv_2208_10416.theorem1_prob_bound_union`), together with the accompanying full-error remark (`Papers.arxiv_2208_10416.remark2_fullError_prob_bound`).

### 2. Small-Constant Regimes in Theorem 2.3 and Theorem 2.4

- **Source location**: `FrameApproximation_ArXiv.tex`, Theorem 2.3 (lines 851–856; proof lines 1408–1417) and Theorem 2.4 (lines 863–872; proof lines 899–902).
- **Note**:
  1. In Theorem 2.3, the constant is stated as $C_a = 20 M (4a + \max\{1-\beta,1\}) C_{\mathbf{W}} C_{\mathbf{f}} (1 + C_{\mathbf{W}} C_{\mathbf{f}})$. Even when all standing assumptions (`A1`, `A2`, $\emptyset \ne \boldsymbol{\Lambda} \subsetneq \boldsymbol{\Omega}$, exact zero-mean variance-$\eta^2$ noise, $M \ge 1$, and $C_{\mathbf{f}} > 0$) hold, letting $C_{\mathbf{f}} > 0$ be sufficiently small sends $C_a \to 0$ while $\mathscr{M}$ still contains well-separated constant images in $[0, M]^{\boldsymbol{\Omega}}$ so that $\ln \mathcal{N}(\mathscr{M}, r) \ge \ln 2 > C_a |\boldsymbol{\Omega}|^{\max\{1-\beta,1\}/2} r^{-1} \log_2 |\boldsymbol{\Omega}|$. Similarly, when $0 < M < r / 10$, the intermediate step $\ln(8M/r + 2) \le \ln(10M/r)$ in line 1411 requires $M/r \ge 1$.
  2. In Theorem 2.4, the lower bound $\varepsilon^* \ge \frac{12 \|\mathbf{A}\|_\infty^2 M}{\sigma_{\min}^2(\mathbf{A})} |\boldsymbol{\Omega}|^{-a}$ in lines 899–901 requires $C_{\mathbf{W}} C_{\mathbf{f}}$ to be bounded away from zero and $a$ to be large enough relative to $\log(1/M)$ when $0 < M < 1$.
- **Formalization & Counterexample**:
  - `Papers.arxiv_2208_10416.theorem4_counterexample_small_constants` constructs an explicit witness ($N = 2$, $r_{\mathrm{ord}} = 1$, $L = 1$, $a = 1$, $\beta = 0$, $r = 1/4$, $M = 2$, $\eta = 2$, $\boldsymbol{\Lambda} = \{(0,0), (0,1)\} \subsetneq \boldsymbol{\Omega}$, $\mathbf{A} = \mathrm{diag}(1, 2, 1, 1)$ satisfying `A1`, $\mathbf{f} \equiv \mathbf{0}$, $\mathbf{g}(0,0) = -2$, $\mathbf{g}(0,1) = 2$ satisfying exact zero-mean variance-$\eta^2$ noise, and $C_{\mathbf{f}} = \ln 2 / (12800\,C_{\mathbf{W}}) > 0$) under all standing hypotheses where the literal Theorem 2.3 upper bound is strictly smaller than $\ln \mathcal{N}(\mathscr{M}, r) \ge \ln 2$.
  - `Papers.arxiv_2208_10416.theorem4_covering_bound` replaces $M$ and $C_{\mathbf{W}} C_{\mathbf{f}}$ in `theorem4Const` by $\max\{M, 1\}$ and $\max\{C_{\mathbf{W}} C_{\mathbf{f}}, 1\}$, which holds unconditionally for all $M > 0$ and $C_{\mathbf{f}} \ge 0$ and recovers the exact paper constant whenever $M \ge 1$ and $C_{\mathbf{W}} C_{\mathbf{f}} \ge 1$ (`theorem4Const_eq_paper_of_one_le`, `theorem4_covering_bound_paper_const`).
  - `Papers.arxiv_2208_10416.theorem2_discrete_error` keeps $M^2$ unmodified in `theorem2Const`, guards $C_{\mathbf{W}} C_{\mathbf{f}}$ via $\max\{C_{\mathbf{W}} C_{\mathbf{f}}, 1\}$, and handles $0 < M < 1$ via `theorem2MinExponent M ≤ a`; whenever $M \ge 1$ and $C_{\mathbf{W}} C_{\mathbf{f}} \ge 1$, `theorem2Const_eq_paper_of_one_le` and `theorem2_discrete_error_paper_const` recover the exact paper constant and $a \ge 1$. In addition, `Papers.arxiv_2208_10416.theorem2_discrete_error_exact` and `Papers.arxiv_2208_10416.theorem2_discrete_error_noiseFree_dyadic_exact` prove the exact unmodified Theorem 2.4 and Eq. (2.25) statements for all $M > 0$ and $C_{\mathbf{f}} \ge 0$ by choosing the existential exponent $a \ge 1$ sufficiently large.

### 3. Periodized Shift Index Set and Constant Factor in Section 2.3 and Theorem 2.5

- **Source location**: `FrameApproximation_ArXiv.tex`, Section 2.3 and Theorem 2.5 (lines 945–952, 966, 972–975, 1046–1089).
- **Discrepancy & Formalization Notes**:
  1. For scale $l \ge J$, the 1-periodized quasi-affine framelet $\psi_{\boldsymbol{\alpha}, l, \mathbf{k}}^{\mathrm{per}}(\mathbf{x}) = \sum_{\mathbf{m} \in \mathbb{Z}^2} \psi_{\boldsymbol{\alpha}, l, \mathbf{k}}(\mathbf{x} + \mathbf{m}) = \sum_{\mathbf{m} \in \mathbb{Z}^2} \psi_{\boldsymbol{\alpha}, l, \mathbf{k} - 2^{\max\{l, J\}}\mathbf{m}}(\mathbf{x})$ (`qaFrameletPer_eq_tsum_shift_period`) is $2^{\max\{l, J\}}$-periodic in the shift index $\mathbf{k}$, so the tight-frame expansion on $[0, 1)^2$ sums over $\mathbf{k} \in \{0, \dots, 2^{\max\{l, J\}} - 1\}^2$ rather than restricting $\mathbf{k}$ to $\boldsymbol{\Omega} = \{0, \dots, 2^J - 1\}^2$ when $l > J$. Restricting $\mathbf{k}$ to $\boldsymbol{\Omega}$ at scales $l > J$ fails even on the Haar system (`Papers.arxiv_2208_10416.waveletDecayNorm_restricted_counterexample`).
  2. In the proof of Theorem 2.5(1) (line 1060), substituting $|\boldsymbol{\Omega}| = 2^{2J}$ into $(\log_2 |\boldsymbol{\Omega}|)^{3/2}$ yields $(2J)^{3/2} = 2\sqrt{2}\,J^{3/2}$, so the discrete prefactor $\widetilde{c}$ acquires a factor of $2\sqrt{2}$ rather than $\sqrt{2}$.
  3. **Explicit parameter range note**: In Theorem 2.5, $\lambda_{l,\boldsymbol{\alpha}}[\mathbf{k}] = 2^{\beta(J - l - 1)}$ satisfies Assumption `A2` (Eq. (2.15)) with $\Upsilon(l,\boldsymbol{\alpha},\mathbf{k}) = J - l - 1 \in \mathbb{N}$ for $0 \le l \le L - 1$, which requires $1 \le L \le J$.
- **Formalization & Counterexample**:
  - `Papers.arxiv_2208_10416.waveletDecayNorm` and `Papers.arxiv_2208_10416.mra_approx_error_le_tail_sq` sum $\mathbf{k}$ over $\{0, \dots, 2^{\max\{l, J\}} - 1\}^2$, `theorem3_asymptotic_approx` states the explicit decomposition-depth condition $1 \le L \le J$, and `theorem3DiscreteConst` records the exact constant factor $2\sqrt{2}$.
  - `Papers.arxiv_2208_10416.waveletDecayNorm_restricted_counterexample` exhibits a bounded function $f \in L_2([0, 1)^2)$ ($f(\mathbf{x}) \in [0, 1]$) on the Haar frame ($n = 1, J = 2, L = 1, \beta = 0$) whose wavelet decay sum vanishes when restricted to $\mathbf{k} \in \mathrm{Grid}(2^J)$, yet satisfies $\|f - f_J\|_{L_2([0, 1)^2)}^2 = 1 / 64 > 0$.

### 4. Orthogonal Wavelet Transform $\ell_\infty$ Operator Norm in Example 2.1(3)

- **Source location**: `FrameApproximation_ArXiv.tex`, Example 2.1(3) (lines 771–776).
- **Note**: For a two-dimensional periodic tensor-product orthonormal wavelet transform matrix $\mathbf{A}$ generated by a univariate conjugate mirror filter $\mathbf{h}$ (with $\mathbf{h}_0 = \mathbf{h}$ and $\mathbf{h}_1[k] = (-1)^{1-k}\mathbf{h}[1-k]$), $\mathbf{A}^T\mathbf{A} = \mathbf{I}$ implies $\sigma_{\min}(\mathbf{A}) = \sigma_{\max}(\mathbf{A}) = 1$, and each row has $\ell_1$-norm bounded above by $\|\mathbf{h}\|_{\ell_1(\mathbb{Z})}^2$. Equality $\|\mathbf{A}\|_\infty = \|\mathbf{h}\|_{\ell_1(\mathbb{Z})}^2$ holds when the filter support injects modulo $N$ (in particular whenever $N$ exceeds the support diameter), but can fail strictly on small periodic grids where opposite-sign filter taps wrap around and cancel.
- **Formalization & Counterexample**:
  - `Papers.arxiv_2208_10416.cmfWaveletMatrix_singularValues` proves both $\sigma_{\min}(\mathbf{A}) = 1$ and $\sigma_{\max}(\mathbf{A}) = 1$, `Papers.arxiv_2208_10416.matLinfOpNorm_cmfWaveletMatrix_le` proves $\|\mathbf{A}\|_\infty \le \|\mathbf{h}\|_{\ell_1(\mathbb{Z})}^2$ unconditionally (the exact upper bound needed for Assumption `A1`), and `Papers.arxiv_2208_10416.matLinfOpNorm_cmfWaveletMatrix_eq_of_injOn` proves exact equality $\|\mathbf{A}\|_\infty = \|\mathbf{h}\|_{\ell_1(\mathbb{Z})}^2$ whenever $k \mapsto k \bmod N$ is injective on $\mathrm{supp}(\mathbf{h})$.
  - `Papers.arxiv_2208_10416.cmfWaveletMatrix_linfOpNorm_lt_sq_l1_wraparound` gives an explicit standard-Lean-axioms counterexample on $N = 2$ using the orthogonal Daubechies-4 filter (`db4Filter1D`), where $\mathbf{A}^T\mathbf{A} = \mathbf{A}\mathbf{A}^T = \mathbf{I}$ yet $\|\mathbf{A}\|_\infty = 2 < \|\mathbf{h}\|_{\ell_1(\mathbb{Z})}^2 = (6 + 3\sqrt{3})/4$.

## Source & Attribution

- **Title**: *Approximation Theory of Wavelet Frame Based Image Restoration*
- **Author(s)**: Jian-Feng Cai, Jae Kyu Choi, Jianbin Yang
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2208.10416 (`arXiv:2208.10416v1`); DOI: https://doi.org/10.1016/j.acha.2024.101712; Applied and Computational Harmonic Analysis
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All mathematical definitions, intermediate lemmas, propositions, theorems, and corollaries in `FrameApproximation_ArXiv.tex` (`arXiv:2208.10416v1`) are proved completely **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms. (Numerical simulation figures in Section 2.2 illustrating empirical PSNR/error trends are non-theorem experimental plots.)
- Cited external background results—including without-replacement Bernstein concentration via Hoeffding's convex comparison, Poisson summation for the 2D Gaussian blur spectrum, total-variation-nonincreasing quantized rounding, and integer $\ell_1$-ball lattice counting—are proved directly in Lean under standard Lean axioms.
- Minor statement discrepancies discovered during formalization (the deterministic hypothesis space in Theorem 2.1, small-constant edge cases in Theorem 2.3 and Theorem 2.4, the periodized shift index set for $l \ge J$ in Section 2.3, the constant factor $2\sqrt{2}$ and explicit $1 \le L \le J$ range in Theorem 2.5, and the upper bound inequality in Example 2.1(3)) are documented in `## Formalization Notes`.

## Module Overview

- `Papers/arxiv_2208_10416/Defs.lean`: 2D pixel grid `Grid N`, discrete $\ell_1/\ell_2/\ell_\infty$ norms, matrix $\ell_\infty$ operator norm and minimum singular value, 1D/2D convolutions, dyadic upsampling, periodization, multi-level fast framelet analysis/synthesis operators, discrete total variation, covering numbers, hypothesis spaces, and standing assumptions `A1` and `A2`.
- `Papers/arxiv_2208_10416/WaveletTransform.lean`: discrete Fourier series, 1D and 2D Unitary Extension Principle (UEP), tensor-product UEP inheritance, spatial UEP identity $\sum_{\boldsymbol{\alpha}} \mathbf{a}_{\boldsymbol{\alpha}} \ast \mathbf{a}_{\boldsymbol{\alpha}}[-\cdot] = \boldsymbol{\delta}$, discrete Young's inequality, adjointness, and multi-level perfect reconstruction $\mathbf{W}^T \mathbf{W} \mathbf{u} = \mathbf{u}$.
- `Papers/arxiv_2208_10416/ProbabilityBounds.lean`: ratio Bernstein probability inequality (Lemma 3.1) for i.i.d. and without-replacement uniform $m$-subset sampling, Lipschitz bounds for full and subset squared errors (Lemma 3.2), uniform covering-net ratio inequality (Proposition 3.3), and discrete restoration error bound (Theorem 2.1 and its accompanying remark).
- `Papers/arxiv_2208_10416/SensingOperators.lean`: operator norm, minimum and maximum singular value analyses for identity, Gaussian blur, and orthogonal wavelet transforms (Example 2.1, with Daubechies-4 wrap-around counterexample).
- `Papers/arxiv_2208_10416/BSplineFrame.lean`: order-$r$ B-spline wavelet frame masks, UEP verification and explicit $r = 2$ piecewise linear B-spline filters, filter $\ell_1$-norm bounds, low-pass difference identity, and discrete total variation domination by wavelet $\ell_1$-norm (Lemma 2.2).
- `Papers/arxiv_2208_10416/TVQuantizationAndCovering.lean`: total-variation-nonincreasing quantized rounding, integer $\ell_1$-ball lattice point bound, covering number bound (Theorem 2.3, with small-constant counterexample witness and amended bound), and threshold/constant bounds for Theorem 2.4.
- `Papers/arxiv_2208_10416/BSplineApproximation.lean`: cardinal B-splines of order $n$, two-scale refinement, quasi-affine framelet systems, Bessel and adjoint Bessel bounds (Lemma 2.6), sampled-image range preservation, and weighted discrete wavelet $\ell_1$-norm domination.
- `Papers/arxiv_2208_10416/DiscreteRestoration.lean`: existence of variational minimizers, full-observation stability and uniqueness, main discrete restoration error bound (Theorem 2.4, exact unmodified statement, exact paper-constant regime, and noise-free dyadic specialization), and joint non-vacuity witness.
- `Papers/arxiv_2208_10416/AsymptoticApproximation.lean`: downsampled 1D/2D spatial UEP identities and periodized MRA two-scale bilinear telescoping on $[0, 1)^2$.
- `Papers/arxiv_2208_10416/ContinuousRestoration.lean`: strong $L_2([0, 1)^2)$ approximate-identity convergence of the periodized cardinal B-spline quasi-interpolant.
- `Papers/arxiv_2208_10416/ContinuousErrorBounds.lean`: periodized Parseval tail bound, $L_\infty$-$L_1$ framelet coefficient bound, exponential quasi-interpolant decay rate, asymptotic discrete and continuous $L_2([0, 1)^2)$ restoration error bounds (Theorem 2.5), dense-mesh remark, joint non-vacuity witness, and restricted shift-range counterexample.
