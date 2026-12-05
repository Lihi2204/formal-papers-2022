# Capacity Scaling Law in Massive MIMO with Antenna Selection (`arXiv:2208.04252v1`)

Lean 4 formalization, under standard Lean axioms, of the mathematical definitions, lemmas,
theorems, corollaries, and remarks of **Chongjun Ouyang, Hao Xu, Xujie Zang, and Hongwen Yang**,
*Capacity Scaling Law in Massive MIMO with Antenna Selection* (`arXiv:2208.04252v1`). Notice
upfront: **Lemma 1** (Section III-B, fixed-$L$ Gaussian convergence of the top-$L$ order
statistic sum) is **formally refuted** under standard Lean axioms (see
[Refuted Key Results](#refuted-key-results) and [Formalization Notes](#formalization-notes)), while
a repaired fixed-threshold central limit theorem is proved and all capacity scaling laws —
Equation (17), Theorem 1 (Section IV), Equations (22)–(23), and Corollary 1 (Section IV) — are
proved unconditionally without relying on Lemma 1.

## Formalization Notes

The notes below record statement discrepancies and minor typographical slips identified during the
Lean 4 formalization of:

- Chongjun Ouyang, Hao Xu, Xujie Zang, and Hongwen Yang,
  *Capacity Scaling Law in Massive MIMO with Antenna Selection*,
  `arXiv:2208.04252v1` (submitted 2022-08-08),
  `conference_101719.tex`.

---

### 1. Fixed-$L$ versus Fixed-Proportion Regime in Lemma 1

- **Source location**: `conference_101719.tex:153-167`
  (Section III-B, Lemma 1, Equations (9)–(11),
  `arXiv:2208.04252v1`), citing S. M. Stigler, *"The asymptotic distribution of the trimmed mean,"*
  The Annals of Statistics, vol. 1, no. 3, pp. 472–477, 1973 (pp. 473–475).
- **Statement in `arXiv:2208.04252v1`**:
  Lemma 1 states that for i.i.d. random variables $x_1, \ldots, x_N$ with cumulative distribution
  function $F(x)$ satisfying (1) $\lim_{x \to +\infty}[F(x) - F(-x)] = 1$ and (2)
  $\forall \alpha > 0$, $\sup\{x : F(x) \le \alpha\} = \inf\{x : F(x) \ge \alpha\}$, and descending
  order statistics $x_{(1)} \ge x_{(2)} \ge \cdots \ge x_{(N)}$, as $N \to +\infty$ and for
  **fixed $L$ ($L < N$)**, the top-$L$ order-statistic sum $Y_N^{(L)} = \sum_{l=1}^L x_{(l)}$
  converges in distribution to a Gaussian random variable $Y \sim \mathcal{N}(\mu_y, \sigma_y^2)$
  with parameters
  $$
    \mu_y = N \int_{\upsilon}^{\infty} x\,\mathrm{d}F(x), \qquad
    \sigma_y^2 = L\left(\sigma^2 + \left(\upsilon - \frac{\mu_y}{L}\right)^2\left(1 - \frac{L}{N}\right)\right),
  $$
  where $F(\upsilon) = 1 - \frac{L}{N}$ and
  $\sigma^2 = \frac{N}{L}\int_{\upsilon}^{\infty} x^2\,\mathrm{d}F(x) - \frac{\mu_y^2}{L^2}$.
- **Note**:
  1. In Stigler (1973, Theorem 1, pp. 473–475), asymptotic normality is established for the
     **trimmed mean** in which the retained fraction $p = L / N \in (0, 1)$ (and hence the
     $(1 - p)$-quantile threshold $\upsilon$ with $F(\upsilon) = 1 - p$) is held fixed as
     $N \to \infty$, so that the number of summed upper order statistics $L = \lfloor p N \rfloor$
     grows linearly with $N$, under a finite second-moment assumption on the upper tail and
     uniqueness of the quantile at level $\alpha = 1 - p \in (0, 1)$.
  2. When $L \ge 1$ is held **fixed** as $N \to \infty$ (the extreme order-statistic regime), both
     $\mu_y(N)$ and $\sigma_y^2(N)$ in Equations (9)–(11) depend on $N$ (with $\mu_y(N) \to +\infty$
     for distributions with unbounded support), and neither the standardized sum
     $(Y_N^{(L)} - \mu_y(N)) / \sigma_y(N)$ nor the unstandardized sum $Y_N^{(L)}$ converges in
     distribution to a Gaussian law. Specifically, for standard Rayleigh fading
     ($m_k = 1 \ge 0.5$, where $|h_{n,k}|^2 \sim \mathrm{Exp}(1) = \mathrm{Gamma}(1, 1)$ has CDF
     $F(x) = (1 - e^{-x})\mathbf{1}_{x \ge 0}$) and fixed $L = 1$, we have $\upsilon_N = \log N$,
     $\mu_y(N) = \log N + 1$, and $\sigma_y^2(N) = 2 - 1 / N$. For an i.i.d. sample
     $x_1, \ldots, x_N \sim \mathrm{Exp}(1)$, the event
     $(Y_N^{(1)} - \mu_y(N)) / \sigma_y(N) \le 0$ is $\{\max_{1 \le l \le N} x_l \le \log N + 1\}$,
     whose exact probability is
     $$
       F(\mu_y(N))^N = \left(1 - \frac{e^{-1}}{N}\right)^N \xrightarrow{N \to \infty} \exp(-e^{-1}) \approx 0.6922 \ne \frac{1}{2} = \Phi(0),
     $$
     while for any fixed real $\mu$ and $v \ge 0$, the unstandardized maximum satisfies
     $\Pr(Y_N^{(1)} \le \max(\mu, 0) + 1) = (1 - e^{-(\max(\mu, 0) + 1)})^N \to 0 < \Phi_{\mu, v}(\max(\mu, 0) + 1)$.
  3. Quantile uniqueness hypothesis (2) is stated in the paper for $\forall \alpha > 0$; at the
     degenerate endpoint $\alpha = 1$, an unbounded-support distribution such as $\mathrm{Exp}(1)$
     has $\{x : F(x) \le 1\} = \mathbb{R}$ and $\{x : 1 \le F(x)\} = \emptyset$, whereas for every
     $\alpha \in (0, 1)$, $\sup\{x : F(x) \le \alpha\} = \inf\{x : \alpha \le F(x)\} = -\log(1 - \alpha)$.
- **Compiling Lean 4 disproofs (standard Lean axioms)**:
  - `Papers.arxiv_2208_04252.lemma0_fixed_L_counterexample`
    and `Papers.arxiv_2208_04252.cdf_expMeasure_one_quantile_unique`
    in [`Papers/arxiv_2208_04252/AsymptoticMoments.lean`](Papers/arxiv_2208_04252/AsymptoticMoments.lean)
    verify on `ProbabilityTheory.expMeasure 1` ($m_k = 1 \ge 0.5$, $L = 1$) that
    $\lim_{x \to \infty}[F(x) - F(-x)] = 1$, quantile uniqueness holds on $(0, 1)$,
    $F(\log N) = 1 - 1 / N$, `asymptoticMean 1 1 N = Real.log N + 1`,
    `asymptoticVar 1 1 N = 2 - 1 / N`, and
    $F(\mu_y(N))^N = (1 - e^{-1} / N)^N \to \exp(-e^{-1}) \ne 1 / 2$.
  - **Two-sided distributional refutation**:
    - `Papers.arxiv_2208_04252.not_tendstoInDistribution_standardized_topLSum_exp_one`:
      the standardized top-$1$ sum $(Y_N^{(1)} - \mu_y(N)) / \sqrt{\sigma_y^2(N)}$ does not
      converge in distribution to `gaussianReal 0 1`.
    - `Papers.arxiv_2208_04252.not_tendstoInDistribution_unstandardized_topLSum_exp_one`:
      the unstandardized top-$1$ sum $Y_N^{(1)}$ does not converge in distribution to any fixed
      Gaussian law `gaussianReal μ v` (including $v = 0$).
    - `Papers.arxiv_2208_04252.not_tendstoInDistribution_topLSum_exp_one`
      and `Papers.arxiv_2208_04252.not_tendstoInDistribution_topLSum_of_iIndepFun_exp_one`
      state both refutations jointly on product measures and on arbitrary probability spaces with
      i.i.d. `expMeasure 1` observations.
- **Amended statements and unconditional proofs of downstream results**:
  - **Fixed-threshold Stigler variance identity and CLT**:
    `Papers.arxiv_2208_04252.variance_stiglerSummand`,
    `Papers.arxiv_2208_04252.mul_variance_stiglerSummand_eq_stiglerVar`,
    and `Papers.arxiv_2208_04252.tendstoInDistribution_stiglerSummand`
    prove Stigler's variance identity (Equations (10)–(11)) and asymptotic normality for the
    threshold-censored summand `stiglerSummand υ x = if υ < x then x else υ` under a finite
    second-moment hypothesis `MemLp (X 0) 2 P`.
  - **Unconditional validity of Equation (17), Theorem 1, Equation (23), and Corollary 1 for fixed $L$**:
    Crucially, none of the paper's capacity scaling theorems require $Y_N^{(L)}$ to be
    asymptotically Gaussian for fixed $L$; they rely only on upper-tail concentration around
    $\frac{L}{m_k}\log N$. In [`Papers/arxiv_2208_04252/CapacityScalingLaw.lean`](Papers/arxiv_2208_04252/CapacityScalingLaw.lean) and
    [`Papers/arxiv_2208_04252/ChannelWitness.lean`](Papers/arxiv_2208_04252/ChannelWitness.lean), we prove unconditionally from incomplete-Gamma
    tail bounds and block-partition concentration that for every fixed $L \ge 1$ and $m_k > 0$:
    - **Equation (17)** ($\lim_{N \to \infty} \mathbb{E}\{\mathcal{R}_{\mathrm{u}}\} = \mathbb{E}\{\mathcal{R}_{\mathrm{a}}\}$, originally argued via Lemma 1 at lines 180–183) holds unconditionally in both difference and ratio forms (`tendsto_expectation_capacityUpperBound_sub_gaussianApproxMean`, `tendsto_expectation_capacityUpperBound_div_gaussianApproxMean`);
    - **Theorem 1** (`tendsto_expectation_capacityUpperBound_div`, `tendsto_scv_capacityUpperBound_zero`), **Equation (23)** (`ae_tendsto_capacityUpperBound_sub_zero`), and **Corollary 1** (`ae_optimalSelectionCapacity_isBigO_log_log`, `expectation_optimalSelectionCapacity_isBigO_log_log`) hold unconditionally on every Nakagami-$m$ channel (and are instantiated on the polar complex Nakagami-$m$ + uniform $[0, 2\pi)$ phase witness `mimo_capacity_scaling_witness`), alongside the Gaussian-approximation counterparts in [`Papers/arxiv_2208_04252/GaussianApproximation.lean`](Papers/arxiv_2208_04252/GaussianApproximation.lean) (`tendsto_gaussianApproxMean_div_deterministicEquivalent`, `tendsto_gaussianApprox_scv_zero`).

---

### 2. Unrectified Negative Tail in Eq. (18) and Minor Source Typos

- **Signed Gaussian integral in Equation (18)** (Section III-B, line 188):
  Equation (18) writes $\sum_{k=1}^K \int_{-\infty}^{\infty} \log_2(1 + \rho_u \beta_k x) f_{X_k}(x)\,\mathrm{d}x$, where $1 + \rho_u \beta_k x < 0$ on the tail $x < -(\rho_u \beta_k)^{-1}$. As the authors note in lines 193–202, $\Pr(X_k < 0) \to 0$ as $N \to \infty$ (Equations (19)–(20)), and replacing $x$ by $|x|$ yields the rectified integral in Equation (21) (Section III-B, line 201). Both `userGaussianApproxSigned` (Eq. (18)) and `userGaussianApprox` (Eq. (21)) are formalized in [`Papers/arxiv_2208_04252/GaussianApproximation.lean`](Papers/arxiv_2208_04252/GaussianApproximation.lean).
- **Minor typographical slips in `conference_101719.tex`**:
  1. **Lines 108 (Equation (2)) and 132**: prints $m_k^{m_j}$ for $m_k^{m_k}$.
  2. **Line 110 (Section II-A)**: prints $\rho_u = \frac{\rho_u}{\sigma^2}$ for $\rho_u = \frac{p_u}{\sigma^2}$.
  3. **Lines 157 (Lemma 1, Equation (9)) and 321 (Appendix, Equation (28))**: prints $N_{\text{r}}$ for $N$.
  4. **Line 195 (Section III-B, Equation (19))**: prints $\mathrm{erf}\!\left(-\mu_k^2 / \sigma_k^2\right)$ inside $\Pr(X_k < 0) = [1 + \mathrm{erf}(\cdot)]/2$ for the exact Gaussian tail argument $-\mu_k / \sqrt{2\sigma_k^2}$. `gaussianReal_real_Iio_zero_eq_erf` in [`Papers/arxiv_2208_04252/GaussianApproximation.lean`](Papers/arxiv_2208_04252/GaussianApproximation.lean) proves the exact $\mathrm{erf}$ formula $\Pr(X_k < 0) = \frac{1}{2}\bigl(1 + \mathrm{erf}(-\mu_k / \sqrt{2\sigma_k^2})\bigr)$, and both `tendsto_erf_neg_sq_asymptoticMean_div_asymptoticVar` in [`Papers/arxiv_2208_04252/AsymptoticMoments.lean`](Papers/arxiv_2208_04252/AsymptoticMoments.lean) and `tendsto_erf_neg_asymptoticMean_div_sqrt_two_mul_asymptoticVar` in [`Papers/arxiv_2208_04252/GaussianApproximation.lean`](Papers/arxiv_2208_04252/GaussianApproximation.lean) prove convergence to $0$ as $N \to \infty$.
  5. **Line 241 (Section IV)**: reads *"termed as the of the squared coefficient of variation (SCV)"*.
  6. **Line 284 (Section VI)**: reads *"sacle"* for *"scale"*.

## Source & Attribution

- **Title**: *Capacity Scaling Law in Massive MIMO with Antenna Selection*
- **Author(s)**: Chongjun Ouyang, Hao Xu, Xujie Zang, Hongwen Yang
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2208.04252 (`arXiv:2208.04252v1`); arXiv cs.IT (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Refuted Key Results

- **Lemma 1** (Section III-B, Equations (9)–(11), `conference_101719.tex:153-167`, `arXiv:2208.04252v1`) — disproved under standard Lean axioms by `Papers.arxiv_2208_04252.lemma0_fixed_L_counterexample`, `Papers.arxiv_2208_04252.not_tendstoInDistribution_standardized_topLSum_exp_one`, `Papers.arxiv_2208_04252.not_tendstoInDistribution_unstandardized_topLSum_exp_one`, `Papers.arxiv_2208_04252.not_tendstoInDistribution_topLSum_exp_one`, and `Papers.arxiv_2208_04252.not_tendstoInDistribution_topLSum_of_iIndepFun_exp_one` (see [Formalization Notes](#formalization-notes)):
  Lemma 1 claims that for fixed $L$ ($L < N$) as $N \to +\infty$, the top-$L$ order-statistic sum $Y_N^{(L)} = \sum_{l=1}^L x_{(l)}$ converges in distribution to a Gaussian random variable $\mathcal{N}(\mu_y, \sigma_y^2)$ with parameters given by Equations (9)–(11). In Stigler (1973), asymptotic normality holds for a fixed **trimmed fraction** $L / N \to p \in (0, 1)$, whereas for fixed $L \ge 1$ as $N \to \infty$ (the extreme-value regime), Gaussian convergence fails on the paper's own standard Rayleigh fading power-gain law $\mathrm{Exp}(1) = \mathrm{Gamma}(1, 1)$ ($m_k = 1 \ge 0.5$, $L = 1$), both with standardization $(Y_N^{(1)} - \mu_y(N)) / \sqrt{\sigma_y^2(N)}$ and without standardization.

**Amended threshold-trimmed CLT**: `Papers.arxiv_2208_04252.variance_stiglerSummand`, `Papers.arxiv_2208_04252.mul_variance_stiglerSummand_eq_stiglerVar`, and `Papers.arxiv_2208_04252.tendstoInDistribution_stiglerSummand`.

**Main theorem status (Lemma 1 vs. Theorem 1)**: Only **Lemma 1** (Section III-B) is refuted. The paper's main capacity-scaling results — **Equation (17)** (`tendsto_expectation_capacityUpperBound_sub_gaussianApproxMean`, `tendsto_expectation_capacityUpperBound_div_gaussianApproxMean`), **Theorem 1** (Section IV), **Equations (22)–(23)**, and **Corollary 1** (Section IV) — do **not** depend on Lemma 1 and are all proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

## Mathematical Scope

All sound definitions, lemmas, theorems, corollaries, and remarks in
`conference_101719.tex` (`arXiv:2208.04252v1`) — together with the
formal fixed-$L$ refutation and amended threshold-trimmed CLT for Lemma 1 and
unconditional proofs of every downstream capacity scaling result — are formalized under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_2208_04252`:

1. **Uplink Massive MIMO System Model and Receive Antenna Selection (Section II)**:
   - Uplink signal model $\mathbf{y} = \sqrt{p_u}\mathbf{G}\mathbf{x} + \mathbf{n} =
     \sqrt{p_u}\mathbf{H}\mathbf{D}^{1/2}\mathbf{x} + \mathbf{n}$ on complex matrices
     $\mathbf{H}, \mathbf{G} \in \mathbb{C}^{N \times K}$ with diagonal large-scale attenuation
     matrix $\mathbf{D} = \mathrm{diag}(\beta_1, \ldots, \beta_K)$, circularly symmetric complex
     Gaussian symbol inputs $\mathbf{x} \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_K)$
     (`uplinkInputMeasure`), and AWGN $\mathbf{n} \sim \mathcal{CN}(\mathbf{0}, \sigma^2
     \mathbf{I}_N)$ (`uplinkNoiseMeasure`) (Equation (1)).
   - Nakagami-$m$ fading power density $f_{n,k}(x) = \frac{1}{\Gamma(m_k)} m_k^{m_k} x^{m_k - 1}
     \exp(-m_k x)$ for $x \ge 0$ (Equation (2)), connected to `ProbabilityTheory.gammaMeasure m_k m_k`
     and the squaring pushforward of `TauCeti.Probability.nakagamiMeasure m_k 1`.
   - Full-array sum-rate capacity $\mathcal{R} = \log_2\det(\mathbf{I}_N + \rho_u \mathbf{G}
     \mathbf{G}^{\mathsf{H}}) = \log_2\det(\mathbf{I}_K + \rho_u \mathbf{G}^{\mathsf{H}}\mathbf{G})$
     (Equation (3)) and exhaustive-search antenna selection capacity
     $\mathcal{R}_{\mathrm{o}}^{(K)} = \max_{S \in \binom{[N]}{L}} \log_2\det(\mathbf{I}_L +
     \rho_u \overline{\mathbf{G}}_S \overline{\mathbf{G}}_S^{\mathsf{H}})$ over all $\binom{N}{L}$
     size-$L$ antenna subsets (Equation (4)).
   - Canonical infinite-array polar complex Nakagami-$m$ + uniform $[0, 2\pi)$ phase + AWGN
     probability-space model (`mimoSampleSpace`, `mimoMeasure`, `mimoFadingProcess`,
     `uplinkSampleSpace`, `uplinkChannelMeasure`).

2. **Sum-Rate Capacity Upper Bound and Asymptotic Moments (Section III & Appendix)**:
   - Descending order-statistic sum-rate upper bound
     $\mathcal{R}_{\mathrm{u}} = \sum_{k=1}^K \log_2\bigl(1 + \rho_u \beta_k \sum_{l=1}^L
     |\bar{h}_{l,k}|^2\bigr) \ge \mathcal{R}_{\mathrm{o}}^{(K)}$ (proved via Sylvester's
     determinant identity and Hadamard's determinant inequality for positive-definite Hermitian
     matrices), with equality $\mathcal{R}_{\mathrm{u}} = \mathcal{R}_{\mathrm{o}}^{(1)}$ when
     $K = 1$ and single-user lower bound $\mathcal{R}_{\mathrm{o}}^{(1)} \le
     \mathcal{R}_{\mathrm{o}}^{(K)}$ (Equation (5)).
   - Exact joint law of the descending order statistics with factorial weight $N!$ on the strictly
     descending chamber (`map_descOrderStat_gammaMeasure_eq_withDensity`, Equation (6)),
     characteristic function $\Phi_k(\omega) = \mathbb{E}[\exp(\mathrm{j}\omega \mathcal{R}_k)]$
     (Equation (7)), and mean extraction via differentiation under the integral sign,
     $\mathbb{E}\{\mathcal{R}_{\mathrm{u}}\} = \sum_{k=1}^K \frac{1}{\mathrm{j}}\Phi_k'(0)$
     (`integral_capacityUpperBound_eq_sum_deriv_userCapacityCharFun`, Equation (8)).
   - Formalization of Stigler's trimmed-moment formulas (Lemma 1, Equations (9)–(11)), a compiling
     Rayleigh fading counterexample (`lemma0_fixed_L_counterexample`, quantile uniqueness
     `cdf_expMeasure_one_quantile_unique`) together with two-sided distributional disproofs for
     both the standardized and unstandardized fixed-$L$ Gaussian limits
     (`not_tendstoInDistribution_standardized_topLSum_exp_one`,
     `not_tendstoInDistribution_unstandardized_topLSum_exp_one`,
     `not_tendstoInDistribution_topLSum_exp_one`,
     `not_tendstoInDistribution_topLSum_of_iIndepFun_exp_one`; see
     [Formalization Notes](#formalization-notes)), and the amended threshold-trimmed sum variance
     identity and central limit theorem (`variance_stiglerSummand`,
     `tendstoInDistribution_stiglerSummand`).
   - Closed-form upper incomplete Gamma definitions and integral representations for the threshold
     $\upsilon_k$ and moments $\sigma_k^2, \bar{\sigma}_k^2, \mu_k$ (Equations (12)–(16)),
     unconditional proof of Equation (17)
     $\lim_{N \to \infty} \mathbb{E}\{\mathcal{R}_{\mathrm{u}}\} = \mathbb{E}\{\mathcal{R}_{\mathrm{a}}\}$
     in both difference and ratio forms
     (`tendsto_expectation_capacityUpperBound_sub_gaussianApproxMean`,
     `tendsto_expectation_capacityUpperBound_div_gaussianApproxMean`), the $K$-fold Gaussian
     approximations and exact $\mathrm{erf}$ negative-tail limit $\Pr(X_k < 0) \to 0$
     (Equations (18)–(21), `gaussianReal_real_Iio_zero_eq_erf`,
     `tendsto_erf_neg_asymptoticMean_div_sqrt_two_mul_asymptoticVar`), the upper incomplete Gamma
     asymptotic expansion $\Upsilon(s, x) / (x^{s - 1} e^{-x}) \to 1$ (NIST DLMF 8.11.2), and the
     asymptotic moment limits $\upsilon_k / (m_k^{-1}\log N) \to 1$,
     $\mu_k / (L \upsilon_k) \to 1$, $\mu_k / L - \upsilon_k \to 0$,
     $\sigma_k^2 / (L^2 \upsilon_k^2) \to 0$, and $\sigma_k^2 / \upsilon_k \to 0$
     (`tendsto_asymptoticMean_div_sub_thresholdUpsilon`,
     `tendsto_asymptoticVar_div_thresholdUpsilon_zero`, Appendix Equations (24)–(25)).

3. **Sum-Rate Capacity Scaling Law and Channel Hardening (Section IV, Section V & Appendix)**:
   - **Theorem 1** (Section IV, Appendix Equations (26)–(28)):
     $$
       \lim_{N \to \infty} \frac{\mathbb{E}\{\mathcal{R}_{\mathrm{u}}\}}{\sum_{k=1}^K \log_2\bigl(1 + L \frac{\rho_u \beta_k}{m_k}\log N\bigr)} = 1
       \qquad \text{and} \qquad
       \lim_{N \to \infty} \frac{\mathbb{V}\{\mathcal{R}_{\mathrm{u}}\}}{\bigl(\mathbb{E}\{\mathcal{R}_{\mathrm{u}}\}\bigr)^2} = 0,
     $$
     proved unconditionally both for the exact Nakagami-$m$ order-statistic sum-rate bound
     $\mathcal{R}_{\mathrm{u}}$ and for the Gaussian approximation $\mathcal{R}_{\mathrm{a}}$.
   - **Equations (22)–(23) and Remark 1** (Section IV):
     mean and variance convergence of the normalized ratio $\mathcal{X}_N$ (Equation (22)),
     almost-sure convergence of the sum-rate bound to its deterministic equivalent (Equation (23)):
     $$
       \mathcal{R}_{\mathrm{u}}(N) - \sum_{k=1}^K \log_2\left(1 + \rho_u \beta_k \frac{L}{m_k}\log N\right)
       \xrightarrow{\mathrm{a.s.}} 0 \quad \text{as } N \to \infty,
     $$
     and the resulting channel-hardening interpretation (Remark 1).
   - **Corollary 1 and Remarks 2–3** (Section IV):
     double-logarithmic capacity scaling $\mathcal{R}_{\mathrm{o}}^{(K)} = \mathcal{O}(\log\log N)$
     almost surely and in expectation via the sandwich inequalities
     $\mathcal{R}_{\mathrm{o}}^{(1)} \le \mathcal{R}_{\mathrm{o}}^{(K)} \le \mathcal{R}_{\mathrm{u}}$
     (Corollary 1), strict decrease of the deterministic equivalent with respect to the Nakagami
     fading parameter $m_k$ (Remark 2), optimality over arbitrary switching architectures and
     selection methods (Remark 3), Section V free-space path-loss formula, and concrete polar
     complex Nakagami-$m$ + uniform $[0, 2\pi)$ phase massive MIMO channel witnesses
     (`mimo_capacity_scaling_witness` and the $K = 4, L = 8$ benchmark `mimo_benchmark_K4_L8`).

---

## Section-to-Module Mapping

| Paper Section / Result | Lean 4 Module | Key Declarations |
|:--- |:--- |:--- |
| Section II-A: Uplink Massive MIMO Channel (Eqs. 1–3) | [`Papers/arxiv_2208_04252/SystemModel.lean`](Papers/arxiv_2208_04252/SystemModel.lean) | `largeScaleDiag`, `largeScaleSqrtDiag`, `channelMatrix`, `uplinkSignal`, `uplinkSignal_channelMatrix`, `uplinkInputMeasure`, `uplinkNoiseMeasure`, `integral_uplinkSignal_eq_zero`, `fadingPowerPDF`, `fadingPowerPDF_eq_gammaPDFReal`, `map_sq_nakagamiMeasure_eq_gammaMeasure`, `snr`, `fullArrayCapacity`, `fullArrayCapacity_eq_dual` |
| Section II-B: Receive Antenna Selection (Eq. 4) | [`Papers/arxiv_2208_04252/SystemModel.lean`](Papers/arxiv_2208_04252/SystemModel.lean) | `candidateSubsets`, `card_candidateSubsets`, `subchannelMatrix`, `subsetCapacity`, `optimalSelectionCapacity`, `exists_optimal_subset` |
| Section III-A: Sum-Rate Upper Bound & Characteristic Function (Eqs. 5–8) | [`Papers/arxiv_2208_04252/SystemModel.lean`](Papers/arxiv_2208_04252/SystemModel.lean) | `descOrderStat`, `topLSum`, `topLSum_eq_sup_candidateSubsets`, `userCapacityBound`, `capacityUpperBound`, `optimalSelectionCapacity_le_capacityUpperBound`, `optimalSelectionCapacity_eq_capacityUpperBound_fin_one`, `singleUserCapacity_le_optimalSelectionCapacity`, `map_descOrderStat_gammaMeasure`, `map_descOrderStat_gammaMeasure_eq_withDensity`, `userCapacityCharFun`, `integral_capacityUpperBound_eq_sum_deriv_userCapacityCharFun` |
| Section III-B & Appendix: Lemma 1 (Refuted), Incomplete-Gamma Quantile & Asymptotic Moments (Eqs. 9–16, 19–20, 24–25) | [`Papers/arxiv_2208_04252/AsymptoticMoments.lean`](Papers/arxiv_2208_04252/AsymptoticMoments.lean) | `tendsto_upperIncompleteGamma_div_rpow_mul_exp_neg_atTop`, `thresholdUpsilon`, `regularizedUpperGamma_mul_thresholdUpsilon`, `asymptoticMean`, `asymptoticTailVar`, `asymptoticVar`, `tendsto_asymptotic_analysis_basic`, `tendsto_mul_thresholdUpsilon_div_log`, `tendsto_asymptoticMean_div_mul_thresholdUpsilon`, `tendsto_asymptoticMean_div_sub_thresholdUpsilon`, `tendsto_asymptoticVar_div_sq_thresholdUpsilon`, `tendsto_asymptoticVar_div_thresholdUpsilon_zero`, `tendsto_erf_neg_sq_asymptoticMean_div_asymptoticVar`, `cdf_expMeasure_one_quantile_unique`, `lemma0_fixed_L_counterexample`, `not_tendstoInDistribution_standardized_topLSum_exp_one`, `not_tendstoInDistribution_unstandardized_topLSum_exp_one`, `not_tendstoInDistribution_topLSum_exp_one`, `not_tendstoInDistribution_topLSum_of_iIndepFun_exp_one`, `variance_stiglerSummand`, `tendstoInDistribution_stiglerSummand` |
| Section III-B, Remark 2, Section V & Appendix: Gaussian Approximation & Deterministic Equivalent (Eqs. 17–21, 26–28) | [`Papers/arxiv_2208_04252/GaussianApproximation.lean`](Papers/arxiv_2208_04252/GaussianApproximation.lean) | `userDeterministicEquivalent`, `deterministicEquivalent`, `tendsto_log_one_add_mul_div_log_one_add_mul`, `tendsto_deterministicEquivalent_div_logb_log`, `strictAntiOn_userDeterministicEquivalent_m`, `strictAntiOn_deterministicEquivalent_uniform_m`, `freeSpacePathLossdB`, `freeSpaceBeta`, `gaussianPDF`, `userGaussianApproxSigned`, `userGaussianApprox`, `gaussianApproxMean`, `userGaussianApproxVar`, `gaussianReal_real_Iio_zero_eq_erf`, `tendsto_erf_neg_asymptoticMean_div_sqrt_two_mul_asymptoticVar`, `tendsto_gaussianApprox_neg_prob_zero`, `tendsto_gaussianApproxMean_sub_deterministicEquivalent`, `tendsto_gaussianApproxMean_div_deterministicEquivalent`, `tendsto_gaussianApprox_scv_zero` |
| Section IV & Appendix: Exact Theorem 1, Deterministic Equivalent, Corollary 1, Remarks 1 & 3 (Eqs. 22–23, 26–28) | [`Papers/arxiv_2208_04252/CapacityScalingLaw.lean`](Papers/arxiv_2208_04252/CapacityScalingLaw.lean) | `measureReal_topLSum_le_block_bound`, `ae_tendsto_topLSum_div_log`, `ae_tendsto_capacityUpperBound_sub_zero`, `tendsto_integral_userCapacityBound_div`, `tendsto_variance_userCapacityBound_div_sq`, `tendsto_expectation_capacityUpperBound_div`, `tendsto_scv_capacityUpperBound_zero`, `tendsto_normalizedRatio_mean_and_variance`, `ae_eventually_optimalSelectionCapacity_sandwich_logb_log`, `ae_optimalSelectionCapacity_isBigO_log_log`, `eventually_expectation_optimalSelectionCapacity_sandwich_logb_log`, `expectation_optimalSelectionCapacity_isBigO_log_log`, `ae_suboptimalSelectionCapacity_isBigO_log_log` |
| Section II-A, Section III-B (Eq. 17) & Section V: Polar Complex Nakagami-$m$ + Uniform Phase + AWGN Witness & Exact Mean Convergence | [`Papers/arxiv_2208_04252/ChannelWitness.lean`](Papers/arxiv_2208_04252/ChannelWitness.lean) | `tendsto_integral_userCapacityBound_sub_userDeterministicEquivalent`, `tendsto_expectation_capacityUpperBound_sub_deterministicEquivalent`, `tendsto_expectation_capacityUpperBound_sub_gaussianApproxMean`, `tendsto_expectation_capacityUpperBound_div_gaussianApproxMean`, `mimoSampleSpace`, `mimoMeasure`, `isProbabilityMeasure_mimoMeasure`, `mimoFadingProcess`, `hasLaw_norm_mimoFadingProcess`, `hasLaw_phase_mimoFadingProcess`, `ae_phase_mem_Ico_mimoFadingProcess`, `hasLaw_normSq_mimoFadingProcess`, `indepFun_mag_phase_mimoFadingProcess`, `iIndepFun_mimoFadingProcess`, `iIndepFun_normSq_mimoFadingProcess`, `uplinkSampleSpace`, `uplinkChannelMeasure`, `integral_uplinkSignal_witness_eq_zero`, `mimo_capacity_scaling_witness`, `mimo_benchmark_K4_L8` |
| Paper Umbrella | [`Papers/arxiv_2208_04252.lean`](Papers/arxiv_2208_04252/) | Re-exports all paper modules |
