# Impedance Variation Detection at MISO Receivers (`arXiv:2211.03677v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 (`v4.36.0`) formalization of **Shaohan Wu, *"Impedance Variation Detection at MISO Receivers"*, `arXiv:2211.03677v1`** (*IEEE Communications Letters*, vol. 26, no. 11, pp. 2591–2595, Nov. 2022, DOI: `10.1109/LCOMM.2022.3208875`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record three places in **Shaohan Wu, *"Impedance Variation Detection at MISO Receivers"*, `arXiv:2211.03677v1`** (source file `MISOdet_v10_11_7_2022.tex`) where an informal equation, sign/uniqueness claim, or corollary statement requires an explicit domain hypothesis or prefactor to hold literally as written, together with the corresponding Lean 4 counterexamples and amended theorems on the paper's canonical matrix carriers.

---

### 1. Section III-A, Equation (18): Omitted Positive Factor $N > 1$ in the LLF Gradient

#### Source Location (`arXiv:2211.03677v1`)

Section III-A (*"ML Estimators"*), page 3, `MISOdet_v10_11_7_2022.tex:371–390`:

> $$\mathcal{L}(\theta; \mathbf{s}) = c - N \sum_{k=1}^L \left[\ln\left(\lambda_k \theta + \sigma_n^2\right) + \frac{s_k}{\lambda_k \theta + \sigma_n^2}\right] \qquad (16)$$
> *"The gradient of the LLF (16) is readily derived, i.e.,*
> $$\nabla \mathcal{L}(\theta) = \sum_{k=1}^L \left[\frac{s_k \lambda_k}{\left(\lambda_k \theta + \sigma_n^2\right)^2} - \frac{\lambda_k}{\lambda_k \theta + \sigma_n^2}\right] \ . \qquad (18)\text{''}$$

#### Mathematical Analysis

Differentiating (16) with respect to $\theta$ yields
$$\frac{d}{d\theta} \mathcal{L}(\theta; \mathbf{s}) = N \sum_{k=1}^L \left[\frac{s_k \lambda_k}{\left(\lambda_k \theta + \sigma_n^2\right)^2} - \frac{\lambda_k}{\lambda_k \theta + \sigma_n^2}\right] = N \cdot \nabla \mathcal{L}(\theta) .$$
Under the paper's standing MISO assumption $N > 1$, the factor $N$ is strictly greater than $1$, so (18) omits this prefactor relative to the literal derivative of (16) (it represents the normalized gradient $\frac{1}{N} \frac{d}{d\theta} \mathcal{L}(\theta; \mathbf{s})$). Because $N > 0$, multiplying by $N$ preserves zeros and signs everywhere, so Fermat's necessary condition $\nabla \mathcal{L}(\hat{\theta}_{\mathrm{ML}}) = 0$ and the sign tests in Algorithm 1 remain equivalent.

#### Formal Verification and Discrepancy Witness in `Papers/arxiv_2211_03677/MLEstimator.lean`

- `Papers.arxiv_2211_03677.hasDerivAt_singleGroupLLF` and `Papers.arxiv_2211_03677.deriv_singleGroupLLF` prove $\frac{d}{d\theta}\mathcal{L}(\theta; \mathbf{s}) = N \cdot \nabla \mathcal{L}(\theta)$ whenever $\lambda_k \theta + \sigma_n^2 \neq 0$ for all $k$.
- `Papers.arxiv_2211_03677.deriv_singleGroupLLF_ne_llfGrad` proves $\frac{d}{d\theta}\mathcal{L}(\theta; \mathbf{s}) \neq \nabla \mathcal{L}(\theta)$ whenever $N > 1$ and $\nabla \mathcal{L}(\theta) \neq 0$.
- `Papers.arxiv_2211_03677.llfGrad_eq_zero_of_isSingleGroupMLE_of_pos` establishes that any interior maximizer $\hat{\theta}_{\mathrm{ML}} > 0$ still satisfies $\nabla \mathcal{L}(\hat{\theta}_{\mathrm{ML}}) = 0$ when $N > 0$.

---

### 2. Section III-A.2 and Algorithm 1: Gradient Sign at $\theta = 0$, Multiple Zero Crossings, and Default $\alpha = 10$

#### Source Location (`arXiv:2211.03677v1`)

Section III-A.2 (*"ML Estimator in general"*) and Algorithm 1, page 3, `MISOdet_v10_11_7_2022.tex:405–428`:

> *"The gradient in (18) is positive when $\theta =0$ and crosses zero only once and then remain negative."*

Algorithm 1 initializes $\theta_l = 0$, $\theta_u = \alpha \sum_{k=1}^L s_k$ with default $\alpha = 10$, $\epsilon = 10^{-3}$, and loops while $\nabla\mathcal{L}(\theta_l)\cdot\nabla\mathcal{L}(\theta_u) < 0$.

#### Mathematical Analysis

1. **Sign of $\nabla \mathcal{L}(0)$**: Evaluating (18) at $\theta = 0$ yields
   $$\nabla \mathcal{L}(0) = \frac{1}{\sigma_n^4} \sum_{k=1}^L \lambda_k (s_k - \sigma_n^2) .$$
   Consequently, for $\sigma_n^2 > 0$, $\nabla \mathcal{L}(0) > 0$ holds if and only if $\sum_{k=1}^L s_k \lambda_k > \sigma_n^2 \sum_{k=1}^L \lambda_k$. When the observed energy lies below the noise floor ($\sum_{k=1}^L s_k \lambda_k < \sigma_n^2 \sum_{k=1}^L \lambda_k$), $\nabla \mathcal{L}(0) < 0$; this is the correlated-fading analogue of the boundary truncation $\hat{\theta}_{\mathrm{ML}} = \max(0, \bar{s} - \sigma_n^2) = 0$ in (19).

2. **Number of positive zero crossings of $\nabla \mathcal{L}(\theta)$**: Clearing denominators in $\nabla \mathcal{L}(\theta) = 0$ gives a rational equation of degree $2L - 1$. Even for a genuine **unit-diagonal** positive-definite correlation matrix $\mathbf{C} = \mathbf{Q}\mathbf{\Lambda}\mathbf{Q}^H$ ($C_{i,i} = 1$, $\mathrm{Tr}(\mathbf{C}) = L$) with $\mathbf{Q} = \mathrm{DFT}_L$ and $\nabla \mathcal{L}(0) > 0$, non-isotropic eigenvalues $\lambda_k > 0$ and sufficient statistics $s_k > 0$ can produce multiple positive roots of $\nabla \mathcal{L}(\theta) = 0$.

3. **Default upper-bound multiplier $\alpha = 10$ in Algorithm 1**:
   - Even when $\nabla \mathcal{L}(0) > 0$ and $\nabla \mathcal{L}(\theta) < 0$ for sufficiently large $\theta$, the default upper bound $\theta_u = 10 \sum_{k=1}^L s_k$ can still satisfy $\nabla \mathcal{L}(\theta_u) > 0$, so Algorithm 1 never enters its `while` loop ($\nabla\mathcal{L}(\theta_l)\nabla\mathcal{L}(\theta_u) \not< 0$).
   - When $\nabla \mathcal{L}(\theta)$ has multiple positive roots inside $[0, 10 \sum_{k=1}^L s_k]$, Algorithm 1 can enter its `while` loop, satisfy the break test $|\nabla \mathcal{L}(\theta_m)| < 10^{-3}$, and return a strictly suboptimal stationary point whose log-likelihood is strictly lower than $\mathcal{L}(0)$ and $\mathcal{L}(1/5)$.

#### Formal Counterexamples and Amended Statements in `MLEstimator.lean` and `BinarySearch.lean`

- **Counterexample to $\nabla \mathcal{L}(0) > 0$** (`Papers/arxiv_2211_03677/MLEstimator.lean`): `Papers.arxiv_2211_03677.llfGrad_zero_neg_counterexample` constructs a genuine system with $N = 2 > 1$, $L = 2$, $\mathbf{C} = \mathbf{Q} = \mathbf{I}_2$ ($\lambda_k = 1$), $\sigma_n^2 = 1 > 0$, and $\mathbf{Y} \in \mathbb{C}^{2 \times 2}$ realizing $s_k = 1/2 > 0$, for which $\nabla \mathcal{L}(0) = -1 < 0$.
- **Unit-diagonal DFT counterexample to unique positive zero crossing** (`Papers/arxiv_2211_03677/BinarySearch.lean`): `Papers.arxiv_2211_03677.llfGrad_multiple_positive_roots_counterexample` constructs a genuine system with $N = 2 > 1$, $L = 3$, $\mathbf{Q} = \mathrm{DFT}_3$, $\mathbf{C} = \mathbf{Q}\,\mathrm{diag}(29/10, 9/100, 1/100)\,\mathbf{Q}^H \succ 0$ having unit diagonal $C_{i,i} = 1$, $\sigma_n^2 = 1 > 0$, and concrete $\mathbf{Y} \in \mathbb{C}^{2 \times 3}$ realizing $\mathbf{s} = (3/2, 1/100, 10)$, for which $\nabla \mathcal{L}(0) > 0$, $\nabla \mathcal{L}(1) < 0$, $\nabla \mathcal{L}(50) > 0$, and $\nabla \mathcal{L}(1000) < 0$, yielding three distinct positive roots $0 < r_1 < 1 < r_2 < 50 < r_3 < 1000$.
- **Counterexamples to Algorithm 1 with default $\alpha = 10$** (`Papers/arxiv_2211_03677/BinarySearch.lean`):
  - `Papers.arxiv_2211_03677.algo1_default_alpha_unbracketed_counterexample` exhibits a unit-diagonal $3 \times 3$ DFT correlation matrix and $2 \times 3$ observation matrix where $\nabla \mathcal{L}(\theta_l) > 0$ and $\nabla \mathcal{L}(\theta_u) > 0$ at $\theta_u = 10 \sum_k s_k = 1151/10$, so `algo1Bounded` exits immediately without iterating.
  - `Papers.arxiv_2211_03677.algo1_suboptimal_local_max_counterexample` exhibits a unit-diagonal $3 \times 3$ DFT correlation matrix ($\lambda = (29/10, 8/100, 2/100)$) where `algo1Bounded` enters the loop and halts cleanly after 3 steps at $\theta_{\mathrm{alg}} = 1151/16$ with $|\nabla \mathcal{L}(\theta_{\mathrm{alg}})| < 10^{-3}$, yet $\mathcal{L}(\theta_{\mathrm{alg}}) < \mathcal{L}(0) < \mathcal{L}(1/5)$.
- **Sharp amended statements**:
  - `Papers.arxiv_2211_03677.llfGrad_zero_eq` and `Papers.arxiv_2211_03677.llfGrad_zero_pos_iff`: $\nabla \mathcal{L}(0) > 0 \iff \sigma_n^2 \sum_{k=1}^L \lambda_k < \sum_{k=1}^L s_k \lambda_k$ (`MLEstimator.lean`).
  - `Papers.arxiv_2211_03677.llfGrad_isotropic_sign`: for an isotropic spectrum $\lambda_k = \lambda_0 > 0$ with $\bar{s} > \sigma_n^2 > 0$, $\nabla \mathcal{L}(\theta)$ is positive on $[0, \theta^*)$, vanishes at the unique root $\theta^* = (\bar{s} - \sigma_n^2)/\lambda_0 > 0$, and is negative on $(\theta^*, \infty)$ (`MLEstimator.lean`).
  - `Papers.arxiv_2211_03677.llfGrad_neg_of_large`: for any $\lambda_k > 0$ and $\sigma_n^2 > 0$, $\nabla \mathcal{L}(\theta) < 0$ whenever $s_k < \lambda_k \theta + \sigma_n^2$ for all $k$ (`MLEstimator.lean`).
  - `Papers.arxiv_2211_03677.exists_root_in_binarySearchIter` and `Papers.arxiv_2211_03677.exists_algo1_terminates`: whenever the initial bracket $[\theta_{l,0}, \theta_{u,0}] \subseteq [0, \infty)$ satisfies $\nabla \mathcal{L}(\theta_{l,0}) > 0 > \nabla \mathcal{L}(\theta_{u,0})$, every iterate $n$ brackets a root $\theta^* \in [\theta_l^{(n)}, \theta_u^{(n)}]$ with width $(\theta_{u,0} - \theta_{l,0}) / 2^n$ and `algo1Bounded` terminates in finitely many steps with $|\nabla \mathcal{L}(\hat{\theta})| < \epsilon$ (`BinarySearch.lean`).

---

### 3. Section III-B, Corollary 1: $N L$ Scaling Factor and Non-Truncated MLE Regime in Bartlett's Test

#### Source Location (`arXiv:2211.03677v1`)

Section III-B (*"GLRT Detectors"*), Corollary 1 (*"GLRT Detector in i.i.d. Fading"*) and its proof, page 3, `MISOdet_v10_11_7_2022.tex:469–492`:

> *"If fading channel is i.i.d. in time, i.e., $\mathbf{C}=\mathbf{I}_L$ and equivalently $\lambda_k=1$ for all $k=1,\dots, L$, then the well-known Bartlett's test is the GLRT detector [13], i.e.,*
> $$t_{\mathrm{BT}} = \ln \left[\frac{(s_1 + s_2)^2}{4 s_1 s_2}\right] \qquad (23)$$
> *where for $i=1,2$, we have defined $s_i \triangleq \frac{1}{L}\sum_{k=1}^L s_{i,k}$ (24)..."*

In the proof (`MISOdet_v10_11_7_2022.tex:483–490`), the paper writes:

$$\max_{\boldsymbol{\theta}} \mathcal{L}(\boldsymbol{\theta} \mid H_0) = -2 N L \left[\ln\left(\frac{s_1 + s_2}{2}\right) + 1\right] \qquad (25)$$

$$\max_{\boldsymbol{\theta}} \mathcal{L}(\boldsymbol{\theta} \mid H_1) = -N L \left[\ln(s_1) + 1 + \ln(s_2) + 1\right] \qquad (26)$$

and concludes that plugging (25) and (26) into (22) yields (23).

#### Mathematical Analysis

1. **Constant factor $N L$**: Subtracting (25) from (26) in the definition of $t_{\mathrm{GLRT}}$ in (22) yields
   $$t_{\mathrm{GLRT}} = N L \ln \left[\frac{(s_1 + s_2)^2}{4 s_1 s_2}\right] = N L \cdot t_{\mathrm{BT}} .$$
   Dropping the positive deterministic factor $N L > 0$ yields an equivalent threshold test ($t_{\mathrm{GLRT}} \gtreqless \gamma \iff t_{\mathrm{BT}} \gtreqless \gamma / (N L)$), but as an algebraic equality between $t_{\mathrm{GLRT}}$ defined in (22) and $t_{\mathrm{BT}}$ defined in (23), the factor $N L$ is present whenever $N L \neq 1$ (and under the standing MISO regime $N > 1$, $L \ge 1$, one has $N L \ge 2$).

2. **Non-truncated MLE condition $s_1, s_2 \ge \sigma_n^2$**: Equations (25) and (26) substitute $\tilde{\theta}_1 + \sigma_n^2 = \frac{s_1 + s_2}{2}$ and $\hat{\theta}_i + \sigma_n^2 = s_i$. Because the i.i.d. MLE in (19) (`\label{eq_mle_iid}`, `MISOdet_v10_11_7_2022.tex:399–402`) is truncated to be non-negative, $\hat{\theta}_{\mathrm{ML}} = \max(0, s_i - \sigma_n^2)$, the identity $\hat{\theta}_i + \sigma_n^2 = s_i$ holds if and only if $s_i \ge \sigma_n^2$ for $i = 1, 2$ (which also implies $\frac{s_1 + s_2}{2} \ge \sigma_n^2 > 0$). When $0 < s_i < \sigma_n^2$, the non-negative MLE truncates at $0$, so $\hat{\theta}_i + \sigma_n^2 = \sigma_n^2 \neq s_i$.

#### Formal Counterexamples and Amended Statements in `Papers/arxiv_2211_03677/GLRTDetector.lean`

- **Counterexample to unscaled equality $t_{\mathrm{GLRT}} = t_{\mathrm{BT}}$**: `Papers.arxiv_2211_03677.corollary_glrt_iid_scale_factor_counterexample` constructs a genuine system with $N = 2 > 1$, $L = 2$, $\mathbf{C} = \mathbf{Q} = \mathbf{I}_2$ ($\mathbf{C} \succ 0$, $C_{i,i} = 1$, $\lambda_k = 1$), $\sigma_n^2 = 1 > 0$, and concrete observation matrices $\mathbf{Y}_1, \mathbf{Y}_2 \in \mathbb{C}^{2 \times 2}$ realizing $s_1 = 2 \ge \sigma_n^2$ and $s_2 = 4 \ge \sigma_n^2$, for which $t_{\mathrm{GLRT}} = 4 \ln(9/8) \neq \ln(9/8) = t_{\mathrm{BT}}$.
- **Counterexample in the boundary-truncation regime $0 < s_i < \sigma_n^2$**: `Papers.arxiv_2211_03677.corollary_glrt_iid_boundary_truncation_counterexample` constructs a genuine system with $N = 2 > 1$, $L = 2$, $\mathbf{C} = \mathbf{Q} = \mathbf{I}_2$ ($\mathbf{C} \succ 0$, $C_{i,i} = 1$, $\lambda_k = 1$), $\sigma_n^2 = 1 > 0$, and concrete observation matrices $\mathbf{Y}_1, \mathbf{Y}_2 \in \mathbb{C}^{2 \times 2}$ realizing $s_1 = 1/2 < \sigma_n^2$ and $s_2 = 1 = \sigma_n^2$, for which $\hat{\theta}_1 = \hat{\theta}_2 = \tilde{\theta}_1 = 0$ and $t_{\mathrm{GLRT}} = 0$, whereas $N L \cdot t_{\mathrm{BT}} = 4 \ln(9/8) > 0$.
- **Sharp amended theorems**:
  - `Papers.arxiv_2211_03677.twoGroupLLF_iid_null_at_mle`: proves (25) when $\frac{s_1 + s_2}{2} \ge \sigma_n^2 > 0$.
  - `Papers.arxiv_2211_03677.twoGroupLLF_iid_alt_at_mle`: proves (26) when $s_1 \ge \sigma_n^2 > 0$ and $s_2 \ge \sigma_n^2 > 0$.
  - `Papers.arxiv_2211_03677.corollary_glrt_iid_eq_mul_bartlett`: proves $t_{\mathrm{GLRT}} = N L \cdot t_{\mathrm{BT}}(s_1, s_2)$ under $\lambda_k = 1$ and $s_1, s_2 \ge \sigma_n^2 > 0$.
  - `Papers.arxiv_2211_03677.glrt_iid_threshold_iff_bartlett_threshold`: proves that for $N, L > 0$ and $s_1, s_2 \ge \sigma_n^2 > 0$, the threshold decision $t_{\mathrm{GLRT}} > \gamma$ is equivalent to $t_{\mathrm{BT}} > \gamma / (N L)$.

## Source & Attribution

- **Title**: *Impedance Variation Detection at MISO Receivers*
- **Author(s)**: Shaohan Wu
- **Copyright**: Copyright © 2022 Shaohan Wu (retained under CC BY 4.0; published in *IEEE Communications Letters*, DOI: `10.1109/LCOMM.2022.3208875`).
- **Source**: https://arxiv.org/abs/2211.03677 (`arXiv:2211.03677v1`); DOI: https://doi.org/10.1109/LCOMM.2022.3208875; arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

In multiple-input single-output (MISO) wireless receivers—especially compact or wearable devices—changes in near-field loading alter the receiver antenna impedance $Z_{A,i}$, which modulates the effective channel variance $\sigma_{h,i}^2 = |Z_L / (Z_{A,i} + Z_L)|^2 \sigma_{g,i}^2$ through the front-end voltage divider with load impedance $Z_L$. Rather than re-estimating $Z_A$ on every packet (which requires energy-intensive load-switching circuitry operations), the paper formulates antenna impedance variation detection across two groups of $L$ training packets as a two-sample hypothesis test on the equality of channel variances:

$$H_0 : \sigma_{h,1}^2 = \sigma_{h,2}^2 \qquad \text{vs.} \qquad H_1 : \sigma_{h,1}^2 \neq \sigma_{h,2}^2 .$$

Every mathematical definition, derivation, lemma, theorem, corollary, algorithm invariant, complexity comparison, and analytical simulation identity in `arXiv:2211.03677v1` (Sections II, III-A, III-B, IV, and the Appendix) is formalized under standard Lean axioms inside `namespace Papers.arxiv_2211_03677` across seven modules built on canonical `Mathlib`, `TauCeti.Probability.Distributions.Gaussian.ProperComplex`, and `PaperLib` carriers (`PaperLib.LinearAlgebra.Matrix.KroneckerTrace`, `PaperLib.LinearAlgebra.Matrix.Spark`, `PaperLib.Probability.Distributions.ComplexGaussianSum`, and `PaperLib.Analysis.SpecialFunctions.BesselCorrelationKernel`):

1. **`Papers/arxiv_2211_03677/Defs.lean`** (Shared Definitions and Canonical Projections):
   - Core signal, covariance, voltage-divider, sufficient-statistic, probability-density, log-likelihood, detector, and Clarke correlation definitions across Equations (1)–(30), accompanied by `_def`/`_apply`/`_iff` simplification APIs.

2. **`Papers/arxiv_2211_03677/SystemModel.lean`** (Section II and Section III Preamble):
   - Training signal reception $\mathbf{u} = \mathbf{h}^T \mathbf{X} + \mathbf{n}_L$ (1), orthogonal equal-energy training sequences $\mathbf{X}\mathbf{X}^H = \frac{P T}{N} \mathbf{I}_N$ (2), normalized DFT submatrix construction (`dftTrainingMatrix`) built from `Matrix.dftMatrix` (`PaperLib.LinearAlgebra.Matrix.Spark`), matched-filter projection $\mathbf{y} = \frac{N}{P T} (\mathbf{u} \mathbf{X}^H)^T = \mathbf{h} + \mathbf{n}$ (3), Fisher–Neyman sufficiency factorization (`sum_normSq_sub_receivedTrainingSignal_eq`, `gaussianLikelihood_receivedTrainingSignal_factorization`), and transformed noise covariance $\sigma_n^2 \mathbf{I}_N$ with $\sigma_n^2 = \frac{N \sigma_L^2}{T P}$ (4).
   - Proper complex Gaussian distribution proofs (`hasLaw_matchedFilterNoise`, `hasLaw_receivedTrainingSignal`, `hasLaw_matchedFilterStatistic`, `hasLaw_channelFromPathGain`, `hasLaw_packetObsMatrix_col`) using `TauCeti.Probability.properComplexGaussianMeasure` and `IndepFun.hasLaw_add_properComplexGaussianMeasure_zero` (`PaperLib.Probability.Distributions.ComplexGaussianSum`).
   - Multi-packet observation matrix $\mathbf{Y}_i \in \mathbb{C}^{N \times L}$ (5), antenna-load voltage divider $\mathbf{h}_{i,k} = \frac{Z_L}{Z_{A,i} + Z_L} \mathbf{g}_{i,k}$ (6), per-packet covariance $(\sigma_{h,i}^2 + \sigma_n^2)\mathbf{I}_N$ (7), induced channel variance $\sigma_{h,i}^2 = \left|\frac{Z_L}{Z_{A,i} + Z_L}\right|^2 \sigma_{g,i}^2$ (8), and the hypothesis test $H_0 : \sigma_{h,1}^2 = \sigma_{h,2}^2$ vs. $H_1 : \sigma_{h,1}^2 \neq \sigma_{h,2}^2$ (9) with `nullHypothesis_iff_norm_add_eq`.
   - Vectorized covariance $\mathbf{\Sigma}_{\mathbf{y}} = \sigma_{h,i}^2 (\mathbf{C} \otimes \mathbf{I}_N) + \sigma_n^2 \mathbf{I}_{NL} = (\sigma_{h,i}^2 \mathbf{C} + \sigma_n^2 \mathbf{I}_L) \otimes \mathbf{I}_N$ (10), positive definiteness (`vecObsCovMatrix_posDef`), sufficient statistic $\mathbf{s}_i = \mathrm{diag}\left(\frac{1}{N} \mathbf{Q}^H \mathbf{Y}_i^T \mathbf{Y}_i^* \mathbf{Q}\right) \ge 0$ (11)–(13), and unitary eigendecomposition $\mathbf{C} = \mathbf{Q}\mathbf{\Lambda}\mathbf{Q}^H$ (14) via `Matrix.IsHermitian.spectral_theorem`.

3. **`Papers/arxiv_2211_03677/AppendixPDF.lean`** (Appendix Equations (29)–(30) and Lebesgue Density Identification):
   - Exact identification of `obsPdfVec` with `TauCeti.Probability.properComplexGaussianPDFReal` and the Radon–Nikodym Lebesgue density of $\mathrm{vec}(\mathbf{Y}_i) \sim \mathcal{CN}(\mathbf{0}_{NL}, \mathbf{\Sigma}_{\mathbf{y}})$ (`obsPdfVec_eq_properComplexGaussianPDFReal`, `properComplexGaussianMeasure_vecObsCovMatrix_eq_withDensity`, `hasPDF_vec_obs`, `pdf_vec_obs_ae_eq_obsPdfVec`).
   - Hjørungnes's four-matrix trace-Kronecker-vectorization reduction (`PaperLib.LinearAlgebra.Matrix.KroneckerTrace`), Kronecker inverse `vecObsCovMatrix_inv_eq_kronecker`, and the complete chain of Appendix identities (29)–(30) reducing $p(\mathbf{y})$ to $p(\mathbf{s}) = \pi^{-NL} \left(\prod_{k=1}^L \beta_k^{-N}\right) \exp\left(-N \sum_{k=1}^L \frac{s_k}{\beta_k}\right)$ (`obsPdfVec_eq_obsPdfTrace`, `obsPdfTrace_eq_obsPdfEigenTrace`, `obsPdfEigenTrace_eq_obsPdfSufficientStat`, `obsPdfVec_eq_obsPdfSufficientStat`).

4. **`Papers/arxiv_2211_03677/MLEstimator.lean`** (Section III-A):
   - Single-group parameter $\theta$ (15), log-likelihood function $\mathcal{L}(\theta; \mathbf{s}) = c - N \sum_{k=1}^L \left[\ln(\lambda_k \theta + \sigma_n^2) + \frac{s_k}{\lambda_k \theta + \sigma_n^2}\right]$ (16), exact equivalence $\ln p(\mathbf{y}) = \ln p(\mathbf{s}) = \mathcal{L}(\theta; \mathbf{s})$ with $c = -N L \ln \pi$, and unconditional existence of $\hat{\theta}_{\mathrm{ML}} \in \arg\max_{\theta \ge 0} \mathcal{L}(\theta; \mathbf{s})$ (`exists_isSingleGroupMLE`) (17).
   - Exact calculus derivative $\frac{d}{d\theta}\mathcal{L}(\theta; \mathbf{s}) = N \cdot \nabla \mathcal{L}(\theta)$ (`hasDerivAt_singleGroupLLF`, `deriv_singleGroupLLF`), proof of the omitted prefactor $N > 1$ in (18) (`deriv_singleGroupLLF_ne_llfGrad`), continuity of $\nabla \mathcal{L}$ on $[0, \infty)$, and Fermat's interior optimality condition (`llfGrad_eq_zero_of_isSingleGroupMLE_of_pos`).
   - Closed-form i.i.d. maximum-likelihood estimator $\hat{\theta}_{\mathrm{ML}} = \max(0, \bar{s} - \sigma_n^2)$ (19) under $\lambda_k = 1$, proving global optimality (`isSingleGroupMLE_mleIid`) and strict uniqueness (`singleGroupLLF_eq_at_mleIid_iff`, `isSingleGroupMLE_iff_eq_mleIid`).
   - Sharp characterization of $\nabla \mathcal{L}(0) > 0$ (`llfGrad_zero_pos_iff`), unique positive root under isotropic spectra (`llfGrad_isotropic_sign`), eventual negativity (`llfGrad_neg_of_large`), and formal counterexample (`llfGrad_zero_neg_counterexample`) for Section III-A.2 (see `## Formalization Notes`).

5. **`Papers/arxiv_2211_03677/BinarySearch.lean`** (Section III-A.2 Multiple-Root formalization notes and Algorithm 1):
   - Unit-diagonal $3 \times 3$ DFT correlation counterexample producing three distinct positive roots of $\nabla \mathcal{L}(\theta) = 0$ (`llfGrad_multiple_positive_roots_counterexample`).
   - Full step-bounded loop semantics for Algorithm 1 (`BinarySearchBracket`, `binarySearchInit`, `binarySearchStep`, `binarySearchIter`, `algo1Bounded`), geometric bracket-width halving $(\theta_u - \theta_l) / 2^n$, sign-change preservation, IVT root enclosure (`exists_root_in_binarySearchIter`), and finite-step termination (`exists_algo1_terminates`) under opposite endpoint gradient signs.
   - Counterexamples showing Algorithm 1 with default $\alpha = 10$ can fail initial bracketing (`algo1_default_alpha_unbracketed_counterexample`) or converge to a strictly suboptimal stationary point (`algo1_suboptimal_local_max_counterexample`).

6. **`Papers/arxiv_2211_03677/GLRTDetector.lean`** (Section III-B):
   - General likelihood ratio test $t(\mathbf{s}) = \mathcal{L}(\mathbf{s} \mid H_1) - \mathcal{L}(\mathbf{s} \mid H_0) \gtreqless \gamma$ (20).
   - **Lemma 1** (`lemma_llf_log_twoGroupJointPdf`, `hasLaw_twoGroup_vec_obs`, `hasPDF_twoGroup_vec_obs`, `pdf_twoGroup_vec_obs_ae_eq_twoGroupJointPdf`): two-group joint Gaussian Lebesgue density and log-likelihood function $\mathcal{L}(\boldsymbol{\theta}) = \ln p(\mathbf{Y}_1, \mathbf{Y}_2; \boldsymbol{\theta})$ in terms of $\mathbf{s} = [\mathbf{s}_1, \mathbf{s}_2]$ (21).
   - **Theorem 1** (`exists_glrt_maximizers`, `theorem_glrt_detector`, `sSup_twoGroupLLF_H0_eq`, `sSup_twoGroupLLF_H1_eq`, `glrtStatistic_eq_sSup_sub_sSup`, `glrtStatistic_nonneg`): GLRT detector $t_{\mathrm{GLRT}}$ (22), unconditional existence and variational `sSup` characterizations over $H_1$ and $H_0$, and non-negativity $t_{\mathrm{GLRT}} \ge 0$.
   - **Corollary 1** (`bartlettStatistic_symm`, `bartlettStatistic_nonneg`, `bartlettStatistic_eq_zero_iff`, `twoGroupLLF_iid_null_at_mle`, `twoGroupLLF_iid_alt_at_mle`, `corollary_glrt_iid_eq_mul_bartlett`, `glrt_iid_threshold_iff_bartlett_threshold`): Bartlett's test statistic $t_{\mathrm{BT}} = \ln\left[\frac{(s_1 + s_2)^2}{4 s_1 s_2}\right]$ (23)–(24), null and alternative i.i.d. maximum log-likelihoods (25)–(26), exact relation $t_{\mathrm{GLRT}} = N L \cdot t_{\mathrm{BT}}$ in the non-truncated regime $s_1, s_2 \ge \sigma_n^2 > 0$, threshold equivalence, and formal counterexamples (`corollary_glrt_iid_scale_factor_counterexample`, `corollary_glrt_iid_boundary_truncation_counterexample`; see `## Formalization Notes`).
   - Actuation probability $P_{\mathrm{act}} = P(t > \gamma \mid H_0) P(H_0) + P(t > \gamma \mid H_1) P(H_1)$ (`actuationProb_eq_cond_add`) (27), Table I per-packet arithmetic and circuitry operation counts, and complexity/energy-efficiency comparisons (`avgCircuitryOpsPerPacket_lt_of_pFA_lt`, `avgCircuitryOpsPerPacket_lt_mleEstimator`).

7. **`Papers/arxiv_2211_03677/SimulationSNR.lean`** (Section IV):
   - Deterministic quadratic-form trace identity and Bochner expectation derivation of post-detection symbol SNR $\rho = \frac{\mathbb{E}[\mathrm{Tr}(\mathbf{h}^T \mathbf{X}\mathbf{X}^H \mathbf{h}^*)]}{T \sigma_L^2} = \frac{P \sigma_{h,i}^2}{\sigma_L^2}$ (28) (`trace_channel_training_quadForm_eq`, `integrable_trace_channel_training_quadForm`, `integral_trace_channel_training_quadForm_eq`, `integral_trace_channel_training_quadForm_div_eq_postDetectionSymbolSNR`, `expected_postDetectionSymbolSNR_eq`, `postDetectionSymbolSNR_eq_div_effectiveNoiseVar`).
   - Clarke's temporal Bessel correlation matrix $C_{i,j} = J_0(2\pi f_d T_s |i - j|)$ (`PaperLib.Analysis.SpecialFunctions.BesselCorrelationKernel`): Hermitian symmetry, positive semidefiniteness, unit diagonal, $|C_{i,j}| \le 1$, $\mathrm{Tr}(\mathbf{C}) = L$, and unitary eigendecomposition (`exists_isUnitaryEigenDecomp_clarkeCorrelationMatrix`).
   - Strict monotonicity of Doppler frequency $f_d = v / \lambda$ (`maxDopplerFreq_strictMono`), Bochner transmit-diversity invariance across $N \in \{4, 16, 64\}$ at fixed total power $P$ and $T = 64$ (`postDetectionSymbolSNR_txDiv_invariant`), and concrete verification of the Section IV dipole ($Z_{A,1} = 72 + 42j\,\Omega$) vs. near-field loaded ($Z_{A,2} = 72 + 100j\,\Omega$) antenna impedance model with $Z_L = 50\,\Omega$, $N = 4$, $T = 64$, and $L = 20$ (`sectionIV_dipole_vs_loaded_verification`). Empirical Monte Carlo ROC curves plotted in Figures 1 and 2 (`ROC_corrCH_L20_N4_7_24_2022.eps` and `ROC_TxDiv_corrCH_L20_N4_7_24_2022.eps`) are numerical simulation plots rather than analytical theorems.

## Section-to-Module Mapping

| Paper Section | Content | Lean Module |
|:--- |:--- |:--- |
| Equations (1)–(30) | Shared definitions, carrier structures, likelihood objectives, test statistics, Clarke correlation kernel | `Papers/arxiv_2211_03677/Defs.lean` |
| Section II-A, Section II-B, Section III preamble | Training model (1)–(4), DFT training matrix, Fisher–Neyman sufficiency, proper complex Gaussian laws, voltage divider (5)–(9), Kronecker covariance and eigendecomposition (10)–(14) | `Papers/arxiv_2211_03677/SystemModel.lean` |
| Appendix | Lebesgue Radon–Nikodym identification with `TauCeti.Probability`, Hjørungnes trace reduction, and PDF derivations (29)–(30) | `Papers/arxiv_2211_03677/AppendixPDF.lean` |
| Section III-A (`\label{eq_theta}`–`\label{eq_mle_iid}`) | Single-group LLF (15)–(16), MLE existence and Fermat condition (17), exact derivative vs. Eq. (18), i.i.d. closed-form MLE (19), gradient sign analysis and counterexample at $\theta = 0$ | `Papers/arxiv_2211_03677/MLEstimator.lean` |
| Section III-A.2 & Algorithm 1 | Unit-diagonal DFT multiple-root counterexample, Algorithm 1 loop semantics, bracket convergence, IVT root enclosure, finite-step termination, default $\alpha = 10$ counterexamples | `Papers/arxiv_2211_03677/BinarySearch.lean` |
| Section III-B (`\label{eq_test}`–`\label{eq_P_act}`) | LRT rule (20), Lemma 1 two-group Gaussian density and LLF (21), Theorem 1 GLRT detector (22), Corollary 1 Bartlett's test (23)–(26), Table I complexity and actuation probability (27) | `Papers/arxiv_2211_03677/GLRTDetector.lean` |
| Section IV | Bochner post-detection symbol SNR derivation (28), Clarke Bessel correlation matrix, Doppler ordering, $N \in \{4, 16, 64\}$ diversity invariance, dipole vs. loaded impedance verification | `Papers/arxiv_2211_03677/SimulationSNR.lean` |

## Statement Fidelity Table

| Informal Claim / Equation | Source Location (`MISOdet_v10_11_7_2022.tex`) | Lean Declaration | Module | Kind | Status | Fidelity & Notes |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Orthogonal training $\mathbf{X}\mathbf{X}^H = \frac{P T}{N}\mathbf{I}_N$, matched filter $\mathbf{y} = \mathbf{h} + \mathbf{n}$, and Fisher–Neyman sufficiency | Eqs. (1)–(3) (`\label{eq_u_vec}`–`\label{eq_y}`, lines 259–273) | `isOrthogonalEqualEnergy_dftTrainingMatrix`, `matchedFilterStatistic_eq_add`, `gaussianLikelihood_receivedTrainingSignal_factorization` | `SystemModel.lean` | `theorem` | Proved | Exact identities on `Matrix (Fin N) (Fin T) ℂ` for $N, T \neq 0$, $P \neq 0$, $\sigma_L^2 > 0$ plus proper complex Gaussian laws. |
| Matched-filter noise covariance $\sigma_n^2 \mathbf{I}_N$ with $\sigma_n^2 = \frac{N \sigma_L^2}{T P}$ | Eq. (4) (`\label{eq_sigma_n}`, lines 275–277) | `matchedFilterNoise_covariance_eq`, `hasLaw_matchedFilterNoise`, `effectiveNoiseVar_pos` | `SystemModel.lean` | `theorem` | Proved | Exact covariance transformation and `TauCeti.Probability` affine Gaussian law. |
| Voltage-divider channel $\mathbf{h}_{i,k} = \frac{Z_L}{Z_{A,i} + Z_L}\mathbf{g}_{i,k}$, variance $\sigma_{h,i}^2$, and test (9) | Eqs. (5)–(9) (`\label{eq_Ys}`–`\label{eq_hyp_test}`, lines 288–316) | `normSq_channelFromPathGain`, `hasLaw_channelFromPathGain`, `hasLaw_packetObsMatrix_col`, `nullHypothesis_iff_norm_add_eq` | `SystemModel.lean` | `theorem` | Proved | Exact complex norm-squared scaling, Gaussian law, and impedance characterization of $H_0$. |
| Kronecker covariance factorization $\mathbf{\Sigma}_{\mathbf{y}} = (\sigma_{h,i}^2 \mathbf{C} + \sigma_n^2 \mathbf{I}_L) \otimes \mathbf{I}_N$ and eigendecomposition | Eqs. (10), (14) (`\label{eq_Yi_dist}`–`\label{eq_Sigma_def}`, lines 326–358) | `vecObsCovMatrix_eq_kronecker`, `vecObsCovMatrix_posDef`, `exists_isUnitaryEigenDecomp_of_posSemidef`, `shiftedCov_eq_mul_diagonal` | `SystemModel.lean` | `theorem` | Proved | Exact Kronecker product, positive definiteness, and spectral-theorem unitary eigendecomposition. |
| Real non-negativity of sufficient statistic $\mathbf{s}_i = \mathrm{diag}\left(\frac{1}{N}\mathbf{Q}^H\mathbf{Y}_i^T\mathbf{Y}_i^*\mathbf{Q}\right)$ | Eq. (13) (`\label{eq_ss}`, lines 346–348) | `decorrelatedSampleCovComplex_eq_ofReal`, `decorrelatedSampleCov_nonneg` | `SystemModel.lean` | `theorem` | Proved | Proves diagonal entries of $\frac{1}{N}\mathbf{Q}^H\mathbf{Y}_i^T\mathbf{Y}_i^*\mathbf{Q}$ are real and $\ge 0$. |
| Lebesgue density of $\mathrm{vec}(\mathbf{Y}_i)$ and Hjørungnes trace identity $\mathrm{Tr}(\mathbf{A}\mathbf{B}\mathbf{C}\mathbf{D}) = \mathrm{vec}(\mathbf{B})^T(\mathbf{C}\otimes\mathbf{A}^T)\mathrm{vec}(\mathbf{D}^T)$ | Appendix (`\label{eq_pdf_y}`, lines 585–599; `[15, eq. (2.116)]`) | `obsPdfVec_eq_properComplexGaussianPDFReal`, `hasPDF_vec_obs`, `pdf_vec_obs_ae_eq_obsPdfVec` | `AppendixPDF.lean` | `theorem` | Proved | Bridges `obsPdfVec` to `TauCeti.Probability`; Hjørungnes trace proved over any `CommSemiring` in `PaperLib.LinearAlgebra.Matrix.KroneckerTrace`. |
| Appendix PDF reduction $p(\mathbf{y}) = p(\mathbf{s}) = \pi^{-NL}\left(\prod_{k=1}^L \beta_k^{-N}\right)\exp\left(-N\sum_{k=1}^L \frac{s_k}{\beta_k}\right)$ | Appendix Eqs. (29)–(30) (`\label{eq_pdf_y}`, lines 585–607) | `obsPdfVec_eq_obsPdfTrace`, `obsPdfTrace_eq_obsPdfEigenTrace`, `obsPdfEigenTrace_eq_obsPdfSufficientStat`, `obsPdfVec_eq_obsPdfSufficientStat` | `AppendixPDF.lean` | `theorem` | Proved | Complete four-stage derivation matching every line of the Appendix. |
| Single-group LLF $\mathcal{L}(\theta; \mathbf{s}) = \ln p(\mathbf{s}; \theta)$ and MLE existence | Eqs. (15)–(17) (`\label{eq_theta}`–`\label{eq_mle}`, lines 365–382) | `log_obsPdfSufficientStat_eq_singleGroupLLF`, `log_obsPdfVec_eq_singleGroupLLF`, `exists_isSingleGroupMLE` | `MLEstimator.lean` | `theorem` | Proved | Exact equality with canonical constant $c = -N L \ln \pi$ and unconditional existence on $[0, \infty)$. |
| Normalized LLF gradient $\nabla\mathcal{L}(\theta)$ vs. derivative of Eq. (16) | Eq. (18) (`\label{eq_grad_hess}`, lines 385–390) | `hasDerivAt_singleGroupLLF`, `deriv_singleGroupLLF`, `deriv_singleGroupLLF_ne_llfGrad`, `llfGrad_eq_zero_of_isSingleGroupMLE_of_pos` | `MLEstimator.lean` | `theorem` | Proved (repaired + discrepancy witness) | Proves $\frac{d}{d\theta}\mathcal{L}(\theta) = N \cdot \nabla\mathcal{L}(\theta)$ and documents the omitted $N > 1$ factor (see `## Formalization Notes`). |
| Closed-form i.i.d. MLE $\hat{\theta}_{\mathrm{ML}} = \max\left(0, \frac{1}{L}\sum_{k=1}^L s_k - \sigma_n^2\right)$ | Eq. (19) (`\label{eq_mle_iid}`, lines 399–403) | `isSingleGroupMLE_mleIid`, `singleGroupLLF_eq_at_mleIid_iff`, `isSingleGroupMLE_iff_eq_mleIid` | `MLEstimator.lean` | `theorem` | Proved | Global maximality on $[0, \infty)$ and strict uniqueness via $\ln x \le x - 1$. |
| Gradient sign at $\theta = 0$ and zero-crossing structure on $[0, \infty)$ | Section III-A.2 (line 409) | `llfGrad_zero_pos_iff`, `llfGrad_isotropic_sign`, `llfGrad_neg_of_large`, `llfGrad_zero_neg_counterexample` | `MLEstimator.lean` | `theorem` | Proved (repaired + counterexample) | Sharp conditions for $\nabla\mathcal{L}(0) > 0$ and unique zero crossing, plus counterexample (see `## Formalization Notes`). |
| Multiple positive roots on unit-diagonal $\mathbf{C}$ and Algorithm 1 binary search | Section III-A.2 & Algorithm 1 (`\label{algo_line_srch}`, lines 407–428) | `llfGrad_multiple_positive_roots_counterexample`, `exists_root_in_binarySearchIter`, `exists_algo1_terminates`, `algo1_default_alpha_unbracketed_counterexample`, `algo1_suboptimal_local_max_counterexample` | `BinarySearch.lean` | `theorem` | Proved (repaired + counterexamples) | Unit-diagonal $\mathrm{DFT}_3$ multiple-root counterexample, full bounded `while`/early-exit termination, and $\alpha = 10$ counterexamples. |
| **Lemma 1 (LLF)**: two-group joint Gaussian density and $\mathcal{L}(\boldsymbol{\theta}) = \ln p(\mathbf{Y}_1, \mathbf{Y}_2; \boldsymbol{\theta})$ | Lemma 1, Eqs. (20)–(21) (`\label{eq_test}`–`\label{eq_llf}`, lines 434–446) | `hasLaw_twoGroup_vec_obs`, `hasPDF_twoGroup_vec_obs`, `pdf_twoGroup_vec_obs_ae_eq_twoGroupJointPdf`, `lemma_llf_log_twoGroupJointPdf` | `GLRTDetector.lean` | `theorem` | Proved | Joint Lebesgue density via `MeasureTheory.prod_withDensity` and exact LLF equality with $c = -2 N L \ln \pi$. |
| **Theorem 1 (GLRT Detector)**: $t_{\mathrm{GLRT}} = \max_{\boldsymbol{\theta}} \mathcal{L}(\boldsymbol{\theta}\mid H_1) - \max_{\boldsymbol{\theta}} \mathcal{L}(\boldsymbol{\theta}\mid H_0)$ | Theorem 1, Eq. (22) (`\label{th_glrt}`, lines 453–465) | `exists_glrt_maximizers`, `theorem_glrt_detector`, `sSup_twoGroupLLF_H0_eq`, `sSup_twoGroupLLF_H1_eq`, `glrtStatistic_eq_sSup_sub_sSup`, `glrtStatistic_nonneg` | `GLRTDetector.lean` | `theorem` | Proved | Algebraic formula (22), unconditional MLE existence, `sSup` characterizations over $H_1$ and $H_0$, and $t_{\mathrm{GLRT}} \ge 0$. |
| **Corollary 1 (GLRT in i.i.d. Fading)**: Bartlett's test $t_{\mathrm{BT}} = \ln\left[\frac{(s_1 + s_2)^2}{4 s_1 s_2}\right]$ | Corollary 1, Eqs. (23)–(26) (`\label{eq_bt}`, lines 469–492) | `twoGroupLLF_iid_null_at_mle`, `twoGroupLLF_iid_alt_at_mle`, `corollary_glrt_iid_eq_mul_bartlett`, `glrt_iid_threshold_iff_bartlett_threshold`, `corollary_glrt_iid_scale_factor_counterexample`, `corollary_glrt_iid_boundary_truncation_counterexample` | `GLRTDetector.lean` | `theorem` | Proved (repaired + counterexamples) | Proves Eqs. (25)–(26) and $t_{\mathrm{GLRT}} = N L \cdot t_{\mathrm{BT}}$ for $s_1, s_2 \ge \sigma_n^2 > 0$, plus counterexamples (see `## Formalization Notes`). |
| Actuation probability $P_{\mathrm{act}}$ and Table I per-packet complexity | Table I, Eq. (27) (`\label{tab_complexity}`, lines 498–525) | `actuationProb_eq_cond_add`, `avgCircuitryOpsPerPacket_lt_of_pFA_lt`, `avgCircuitryOpsPerPacket_lt_mleEstimator` | `GLRTDetector.lean` | `theorem` | Proved | Measure-theoretic total-probability identity and Table I arithmetic/circuitry operation bounds. |
| Post-detection symbol SNR $\rho = \frac{\mathbb{E}[\mathrm{Tr}(\mathbf{h}^T\mathbf{X}\mathbf{X}^H\mathbf{h}^*)]}{T\sigma_L^2} = \frac{P\sigma_{h,i}^2}{\sigma_L^2}$ and Section IV models | Section IV, Eq. (28) (`\label{sec_sim}`, lines 528–563) | `integral_trace_channel_training_quadForm_div_eq_postDetectionSymbolSNR`, `clarkeCorrelationMatrix_posSemidef`, `exists_isUnitaryEigenDecomp_clarkeCorrelationMatrix`, `postDetectionSymbolSNR_txDiv_invariant`, `sectionIV_dipole_vs_loaded_verification` | `SimulationSNR.lean` | `theorem` | Proved | Bochner integral derivation of Eq. (28), Clarke Bessel correlation PSD & unit diagonal, $N \in \{4, 16, 64\}$ invariance, and dipole vs. loaded verification. |

## Build & Verification

To build and verify this formalization from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2211_03677'
lake exe axioms --module 'Papers.arxiv_2211_03677'
```
