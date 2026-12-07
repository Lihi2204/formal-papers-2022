# Randomized Privacy Budget Differential Privacy (`arXiv:2209.01468v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The items below document minor formula and domain discrepancies identified when formalizing Meisam Mohammady, *Randomized Privacy Budget Differential Privacy* (`arXiv:2209.01468v1`, `main.tex`). Each entry includes a compiling Lean witness or counterexample and the corresponding amended statement.

### 1. Inner Lower Limit in the $\ell_2$ Utility Formula (Section 4.4, Table 1, `main.tex:420`)

- **Compiled source statement**: Table 1 (`main.tex:420`) writes the $\ell_2$ utility (root-mean-square error) of the Randomized DP Laplace mechanism as
  $$\sqrt{2 \iint_0^\infty M_{1/b}(-u)\,du\,dx}.$$
- **Note**: With both lower integration limits set to $0$, the inner integral $\int_0^\infty M_{1/b}(-u)\,du = \mathbb{E}[b] > 0$ is a positive constant independent of $x$, so the outer integral over $x \in (0, \infty)$ diverges to $+\infty$ for every valid distribution of $1/b$. Because $\mathbb{E}[W^2 \mid U] = 2/U^2 = 2 \int_0^\infty \int_x^\infty e^{-Uu}\,du\,dx$, the inner integral must run from $x$ to $\infty$:
  $$\sqrt{\mathbb{E}[W^2]} = \sqrt{2 \int_0^\infty \int_x^\infty M_{1/b}(-u)\,du\,dx} = \sqrt{2 \int_0^\infty x\,M_{1/b}(-x)\,dx}.$$
- **Counterexample & amended statements (`Papers/arxiv_2209_01468/UtilityAndNecessary.lean`)**:
  - Counterexample at $\nu = \delta_1$: `degenerate_l2_table_integral_diverges` proves that $x \mapsto \int_0^\infty M_{\delta_1}(-u)\,du$ is not integrable on $(0, \infty)$, whereas $\int_0^\infty \int_x^\infty M_{\delta_1}(-u)\,du\,dx = 1$ (giving RMSE $\sqrt{2}$).
  - Amended identities: `randLaplace_l2_second_moment_eq`, `integral_Ioi_Ioi_mgf_neg_eq`, and `randLaplace_l2_rmse_eq`.

### 2. Additive $\ln 2$ Constant in the Differential Entropy Formula (Section 4.4, Table 1, `main.tex:420`)

- **Compiled source statement**: Table 1 (`main.tex:420`) writes the differential entropy of the Randomized DP Laplace mechanism as
  $$\int_0^\infty -M'_{1/b}(-x) \cdot \ln M'_{1/b}(-x)\,dx.$$
- **Note**: Because the mixture density on $\mathbb{R}$ is $p_\nu(w) = \frac{1}{2} M'_{1/b}(-|w|)$, integrating $-p_\nu(w) \ln p_\nu(w)$ over $(-\infty, \infty) = (-\infty, 0) \cup (0, \infty)$ yields
  $$2 \int_0^\infty -\frac{1}{2} M'_{1/b}(-x) \ln\!\left(\frac{1}{2} M'_{1/b}(-x)\right) dx = \int_0^\infty -M'_{1/b}(-x) \ln M'_{1/b}(-x)\,dx + \ln 2,$$
  since $\int_0^\infty M'_{1/b}(-x)\,dx = 1$. Thus the entry in Table 1 omits the additive constant $+\ln 2$.
- **Counterexample & amended statements (`Papers/arxiv_2209_01468/UtilityAndNecessary.lean`)**:
  - Counterexample at $\nu = \delta_1$: `degenerate_entropy_table_missing_log_two` proves that the differential entropy of $\mathrm{Lap}(0, 1)$ is $1 + \ln 2$ rather than $1$.
  - Amended identities: `randLaplace_entropy_eq` and `randLaplace_entropy_eq_deriv_mgf`.

### 3. General Bernoulli Privacy Bound Without Cross-Term Condition (Section 4.5.1, Theorem 4.8, `main.tex:531-534`)

- **Compiled source statement**: Theorem 4.8 (`main.tex:531-534`) states that for every Bernoulli inverse-scale distribution $1/b \sim f_{B, 1/b_0, 1/b_1}(\cdot; p)$, the Randomized DP Laplace mechanism satisfies
  $$\ln\!\left[p \cdot e^{\Delta q / b_0} + (1 - p) \cdot e^{\Delta q / b_1}\right]\text{-differential privacy}.$$
- **Note**: By Theorem 4.3 (`main.tex:261-268`), the exact privacy parameter is $\ln(\mathbb{E}[1/b] / M'_{1/b}(-\Delta q))$. Expanding $M'_{1/b}(-\Delta q) M_{1/b}(\Delta q) - \mathbb{E}[1/b]$ for a two-point distribution on $\{b_0^{-1}, b_1^{-1}\}$ gives
  $$p(1 - p)\left[b_0^{-1}\!\left(e^{\Delta q (b_1^{-1} - b_0^{-1})} - 1\right) + b_1^{-1}\!\left(e^{\Delta q (b_0^{-1} - b_1^{-1})} - 1\right)\right].$$
  When $p \in (0, 1)$, $b_0 \ne b_1$, and $\Delta q$ is small (e.g. $b_0 = 1$, $b_1 = 10/11$, $p = 1/2$, $\Delta q = 1/2$), this bracket is strictly negative, so $\mathbb{E}[1/b] / M'_{1/b}(-\Delta q) > M_{1/b}(\Delta q)$ and the mechanism violates $\ln[p e^{\Delta q / b_0} + (1 - p) e^{\Delta q / b_1}]$-differential privacy near $q(d)$.
- **Counterexample & amended statements (`Papers/arxiv_2209_01468/DiscreteDistributions.lean`)**:
  - Counterexample: `bernoulli_log_mgf_dp_counterexample` proves that on `Fin 2 → Bool` with sensitivity $\Delta q = 1/2$, $b_0 = 1$, $b_1 = 10/11$, and $p = 1/2$, the mechanism does not satisfy $\ln[\frac{1}{2} e^{1/2} + \frac{1}{2} e^{11/20}]$-differential privacy.
  - Amended statements: `bernoulli_randLaplace_isPureDP` establishes pure differential privacy unconditionally with the exact Theorem 4.3 parameter `randLaplacePrivacyParam_bernoulli`, `bernoulli_randLaplace_isPureDP_max` establishes $\max(\Delta q / b_0, \Delta q / b_1)$-differential privacy unconditionally, and `bernoulli_randLaplace_isPureDP_log_mgf` recovers the $\ln[p e^{\Delta q / b_0} + (1 - p) e^{\Delta q / b_1}]$-differential privacy bound under the non-negative cross-term condition (witnessed non-vacuously for $b_0 \ne b_1$ by `bernoulli_log_mgf_dp_nonvacuous`).

### 4. Log-Convexity Half-Line Domain and Analytic Regularity Hypotheses (`main.tex:153-156, 261-268, 648-655`)

- **Half-line log-convexity (Theorem 4.1, `main.tex:153-156`)**: The Randomized DP Laplace mixture density $p_\nu(w) = \frac{1}{2}\int u e^{-u|w|}\,d\nu(u)$ is symmetric and peaks at $w = 0$, so it is log-convex on each half-line $[0, \infty)$ (`logConvexOn_randLaplaceDensity`) and $(-\infty, 0]$ (`logConvexOn_randLaplaceDensity_Iic`), but not across $0$ on all of $\mathbb{R}$ (witnessed at $\nu = \delta_1$ by `not_logConvexOn_univ_randLaplaceDensity_dirac`).
- **MGF differentiability and finite positive truncated-Gaussian domain (Theorems 4.3 and 4.13, `main.tex:261-268, 648-655`)**: `randLaplaceMechanism_isPureDP` assumes $0 \in \mathrm{int}(\mathrm{integrableExpSet}(\mathrm{id}, \nu))$ so that the MGF derivative exists at $0$ and $-\Delta q \le 0$ (`randLaplaceMechanism_isPureDP_of_pos` weakens this to finite mean $\int u\,d\nu < \infty$ whenever $\Delta q > 0$). `truncatedGaussian_randLaplace_isPureDP` takes finite positive truncation bounds $0 \le a < b$ and $\sigma > 0$, matching the finite-endpoint formula $\phi(\beta), \Phi(\beta)$ in Theorem 4.13 and Algorithm 1.

## Source & Attribution

- **Title**: *Randomized Privacy Budget Differential Privacy*
- **Author(s)**: Meisam Mohammady
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2209.01468 (`arXiv:2209.01468v1`); arXiv cs.CR (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

This formalization covers all mathematical definitions, lemmas, propositions, theorems, and corollaries in Meisam Mohammady, *Randomized Privacy Budget Differential Privacy* (`arXiv:2209.01468v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

The paper analyzes **Randomized Privacy Budget Differential Privacy**, where the scale parameter $b > 0$ of a Laplace mechanism $M_q(d, b) = q(d) + \mathrm{Lap}(b)$ is randomized by drawing the inverse scale $U = 1/b > 0$ from a probability distribution $\nu$ with moment-generating function $M_U(t) = \mathbb{E}[e^{tU}]$. Every declaration is isolated inside `namespace Papers.arxiv_2209_01468` and built on measure-theoretic differential privacy, Laplace, Gamma, Uniform, Gaussian, moment-generating function, and log-convexity APIs.

Formula and domain discrepancies in `arXiv:2209.01468v1` (two entries of Table 1, the general Bernoulli privacy upper bound in Theorem 4.8, and half-line log-convexity in Theorem 4.1) are documented in `## Formalization Notes`, accompanied by compiling Lean witnesses, counterexamples, and amended theorems.

## Module & Statement Mapping

| Paper Section & Statement (`main.tex`, `arXiv:2209.01468v1`) | Lean Module | Key Declarations in `Papers.arxiv_2209_01468` |
|:--- |:--- |:--- |
| §2, Definition 2.1 (`(\epsilon, \delta)`-DP) | `Basic.lean` | `IsMechanismApproxDP`, `IsMechanismPureDP`, `IsSeedMechanismApproxDP`, `isMechanismApproxDP_iff_isDifferentiallyPrivate` |
| §2, Definition 2.2 (Usefulness) | `Basic.lean` | `IsUseful`, `isUseful_real_iff` |
| §3, Theorem 3.1 (Laplace Mechanism) | `Basic.lean` | `laplaceScalarMechanism_isPureDP`, `laplaceMechanism_isPureDP`, `laplaceScalarMechanism_isUseful` |
| §3–§4.1, Randomized Laplace Mixture | `Basic.lean` | `randLaplaceMechanism`, `isProbabilityMeasure_randLaplaceMechanism`, `randLaplaceDensity`, `randLaplaceMechanism_eq_withDensity` |
| §4.1, Theorem 4.1 (Search Space & Log-Convexity) | `MGFAndPrivacy.lean` | `randLaplaceDensity_eq_half_deriv_mgf`, `randLaplaceMechanism_real_Ioi_eq`, `logConvexOn_randLaplaceDensity`, `logConvexOn_randLaplaceDensity_Iic`, `not_logConvexOn_univ_randLaplaceDensity_dirac`, `randLaplaceMechanism_injective` |
| §4.1, Theorem 4.2 (MGF of Linear Combinations) | `MGFAndPrivacy.lean` | `mgf_linearCombination` |
| §4.3, Theorem 4.3 (Pure DP of Randomized Laplace) | `MGFAndPrivacy.lean` | `randLaplacePrivacyParam`, `randLaplaceMechanism_isPureDP`, `randLaplaceMechanism_isPureDP_of_pos` |
| §4.3, Corollary 4.4 (DP of Combined PDFs) | `MGFAndPrivacy.lean` | `combinedRandLaplacePrivacyParam`, `randLaplaceMechanism_linearCombination_isPureDP` |
| §4.4, Corollary 4.5 (Optimal Usefulness) | `UtilityAndNecessary.lean` | `randLaplaceMechanism_real_Icc_eq`, `randLaplaceMechanism_isUseful`, `optimalUsefulness_eq_one_sub_sInf` |
| §4.4, Table 1 ($\ell_1$, $\ell_2$, Entropy, Usefulness) | `UtilityAndNecessary.lean` | `randLaplace_l1_error_eq`, `randLaplace_l2_second_moment_eq`, `integral_Ioi_Ioi_mgf_neg_eq`, `randLaplace_l2_rmse_eq`, `randLaplace_entropy_eq`, `randLaplace_entropy_eq_deriv_mgf` |
| §4.4, Theorem 4.6 (Necessary Condition) | `UtilityAndNecessary.lean` | `randLaplace_usefulness_le_baseline`, `randLaplace_necessary_condition_of_improves` |
| §4.5.1, Theorem 4.7 (Degenerate Distribution) | `DiscreteDistributions.lean` | `degenerateInvScaleMeasure`, `randLaplacePrivacyParam_degenerate`, `degenerate_randLaplace_isPureDP`, `degenerate_necessary_condition_eq` |
| §4.5.1, Theorem 4.8 (Bernoulli Distribution) | `DiscreteDistributions.lean` | `bernoulliInvScaleMeasure`, `bernoulli_randLaplace_isPureDP`, `bernoulli_randLaplace_isPureDP_log_mgf`, `bernoulli_log_mgf_dp_counterexample`, `bernoulli_log_mgf_dp_nonvacuous` |
| §4.5.2, Theorem 4.9 & Lemma 4.10 (Gamma) | `ContinuousDistributions.lean` | `gamma_randLaplacePrivacyParam_eq`, `gamma_randLaplace_isPureDP`, `gamma_satisfies_necessary_condition` |
| §4.5.2, Theorem 4.11 & Lemma 4.12 (Uniform) | `ContinuousDistributions.lean` | `uniform_randLaplacePrivacyParam_eq`, `uniform_randLaplace_isPureDP`, `uniform_satisfies_necessary_condition` |
| §4.5.2, Theorem 4.13 & Lemma 4.14 (Truncated Gaussian) | `ContinuousDistributions.lean` | `truncatedGaussianMeasure`, `integral_id_truncatedGaussianMeasure`, `truncatedGaussian_randLaplace_isPureDP`, `truncatedGaussian_satisfies_necessary_condition` |
| §4.6, Corollary 4.15 (Combined RVs & Algorithm 1) | `CombinedDistributions.lean` | `combined_rv_usefulness`, `combined_rv_optimal_usefulness_eq`, `threeComponent_randLaplace_isPureDP`, `threeComponent_randLaplace_isUseful`, `exists_threeComponent_randLaplace_witness` |
