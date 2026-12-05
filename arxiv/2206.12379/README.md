# The Bayes Estimator of a Conditional Density: Consistency

Lean 4 formalization of Agustín G. Nogales, *"The Bayes Estimator of a Conditional Density: Consistency"* (`arXiv:2206.12379v1`), carried out under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following three statement discrepancies were identified while formalizing Agustín G. Nogales, *"The Bayes Estimator of a Conditional Density: Consistency"* (`arXiv:2206.12379v1`, 24 June 2022). Each discrepancy is accompanied by a machine-checked counterexample on canonical measure spaces satisfying all standing hypotheses of the paper, together with the repaired mathematical statement.

---

### 1. Finite-Sample Optimality under Squared $L^1$ and Squared Total Variation Loss

- **Source location**: `main.tex`, Section 3, lines 183–194 and 214–225 (citing Theorems 1 and 2 of Nogales 2022b; restated in Theorem 1(a)–(b), lines 345–349).
- **Source statement**: For a separable $\sigma$-algebra $\mathcal{A}_2$, the posterior predictive conditional distribution $(R^*_{n, x'})^{p_2 \mid p_1 = x_1}$ is claimed to minimize the Bayes risk under squared total variation loss $\sup_{A_2 \in \mathcal{A}_2} \lvert M(x', x_1, A_2) - R_\theta^{p_2 \mid p_1 = x_1}(A_2) \rvert^2$, and its $\mu_2$-density $(f^*_{n, x'})^{X_2 \mid X_1 = x_1}$ is claimed to minimize the Bayes risk under squared $L^1$ loss $\left(\int_{\Omega_2} \lvert d(x', x_1, t) - f_\theta^{X_2 \mid X_1 = x_1}(t) \rvert \, \mathrm{d}\mu_2(t)\right)^2$.
- **Note**: While the posterior predictive conditional distribution minimizes the Bayes risk for each fixed measurable event $A_2 \in \mathcal{A}_2$ individually (since the conditional expectation is the $L^2$-projection in a Hilbert space), taking the supremum over $A_2 \in \mathcal{A}_2$ (total variation) or integrating the absolute difference ($L^1$ norm) before squaring leaves the Hilbert-space geometry whenever $\lvert \Omega_2 \rvert \ge 3$ (on a two-point space $\Omega_2 = \{0, 1\}$, both norms reduce to a single event difference and optimality holds).
- **Counterexample (`Papers.arxiv_2206_12379.not_postPredCondDensity_sq_L1_error_le`, `not_postPredCondEventProb_sq_tv_error_le`)**: Let $n = 0$, $\Omega_1 = \{\star\}$, $\Omega_2 = \Theta = \{0, 1, 2\}$ with counting measure $\mu_2$, prior $Q = (1/2, 1/4, 1/4)$, and deterministic kernel $R_\theta = \delta_{(\star, \theta)}$. The Bayes conditional density estimator is $(1/2, 1/4, 1/4)$, which achieves expected squared $L^1$ error
  $$\frac{1}{2} \cdot 1^2 + \frac{1}{4} \cdot \left(\frac{3}{2}\right)^2 + \frac{1}{4} \cdot \left(\frac{3}{2}\right)^2 = \frac{13}{8} = 1.625$$
  and expected squared total variation error $13/32 = 0.40625$. The alternative estimator $d_{\mathrm{alt}} = (3/5, 1/5, 1/5)$ strictly outperforms it with expected squared $L^1$ error
  $$\frac{1}{2} \cdot \left(\frac{4}{5}\right)^2 + \frac{1}{4} \cdot \left(\frac{8}{5}\right)^2 + \frac{1}{4} \cdot \left(\frac{8}{5}\right)^2 = \frac{8}{5} = 1.6 < \frac{13}{8}$$
  and expected squared total variation error $2/5 = 0.4 < 13/32$.
- **Formalized statement**: In `FiniteSampleOptimality.lean`, finite-sample Bayes optimality is proved for event-wise quadratic loss (`postPredCondEventProb_sq_error_le`), supremum-outside-expectation quadratic loss (`iSup_postPredCondEventProb_sq_error_le`), and general integrated $L^2(\mu_2 \times \Pi_n)$ conditional-density loss (`postPredCondDensity_L2_error_le`). Importantly, this finite-sample discrepancy does **not** affect the asymptotic consistency results of Theorem 1 (`theorem_1_consistency`), where the $L^1$, squared-$L^1$, total variation, and squared total variation risks of the Bayes estimator all converge to $0$ as $n \to \infty$.

---

### 2. Posterior Predictive Conditional PMF in Example 2 (Coin-Tossing Model)

- **Source location**: `main.tex`, Section 5, Example 2, lines 473–480 (quoting Nogales 2022b, Example 2).
- **Source statement**: With uniform prior $Q = \mathrm{Unif}(0, 1)$ and joint PMF $f_\theta(0, 0) = f_\theta(1, 0) = \theta(1 - \theta)$, $f_\theta(0, 1) = (1 - \theta)^2$, $f_\theta(1, 1) = \theta^2$, the displayed posterior predictive conditional PMF is written with denominators $2n + n_{+0}(k') + 2n_{01}(k') + 3$ and $2n + n_{+0}(k') + 2n_{01}(k') + 4$ and numerators $2n + 2$, $n_{+0}(k') + 2n_{01}(k') + 1$, and $2n + 3$.
- **Note**: For a sample $k' \in (\{0, 1\}^2)^n$, the likelihood is $\prod_{i=1}^n f_\theta(k'_i) = \theta^a (1 - \theta)^b$ where $b = n_{+0}(k') + 2n_{01}(k')$ and $a = 2n - b$ satisfy $a + b = 2n$. Hence the exact posterior given $k'$ is $\mathrm{Beta}(a + 1, b + 1)$, which has normalizing constant $\mathrm{B}(a + 1, b + 1)$ of total weight $a + b + 2 = 2n + 2$. Integrating the joint PMF against $\mathrm{Beta}(a + 1, b + 1)$ gives uniform denominator $2n + 3$ and numerators $a + 1$, $b + 2$, $b + 1$, and $a + 2$ at $(0, 0)$, $(0, 1)$, $(1, 0)$, and $(1, 1)$, respectively.
- **Counterexample (`Papers.arxiv_2206_12379.coin_counterexample_zero_zero`, `coin_counterexample_one_zero`)**: At $n = 1$ with observed sample $k' = ((0, 0))$, we have $n_{+0}(k') = 1$, $n_{01}(k') = 0$, $a = 1$, and $b = 1$. The true Bayes conditional PMF evaluates to $2/5$ at both $(0, 0)$ and $(1, 0)$ (and $3/5$ at $(0, 1)$ and $(1, 1)$), whereas the displayed formula evaluates to $2/3$ at $(0, 0)$ and $5/7$ at $(1, 0)$ (so the probabilities for $k_1 = 0$ even sum to $2/3 + 2/6 = 1$ with swapped values, while for $k_1 = 1$ they sum to $5/7 + 2/7 = 1$ with distorted values).
- **Amended formula (`coinRepairedEstimator`, `coin_posteriorPredictive_condPMF_eq`)**:
  $$(f^*_{n, k'})^{X_2 \mid X_1 = k_1}(k_2) = \begin{cases}
    \dfrac{2n - n_{+0}(k') - 2n_{01}(k') + 1}{2n + 3} & \text{if } k_1 = 0,\; k_2 = 0,\\[1ex]
    \dfrac{n_{+0}(k') + 2n_{01}(k') + 2}{2n + 3} & \text{if } k_1 = 0,\; k_2 = 1,\\[1ex]
    \dfrac{n_{+0}(k') + 2n_{01}(k') + 1}{2n + 3} & \text{if } k_1 = 1,\; k_2 = 0,\\[1ex]
    \dfrac{2n - n_{+0}(k') - 2n_{01}(k') + 2}{2n + 3} & \text{if } k_1 = 1,\; k_2 = 1.
  \end{cases}$$

---

### 3. Posterior Predictive Conditional Distribution in Example 3 (Bivariate Normal Model)

- **Source location**: `main.tex`, Section 5, Example 3, lines 506–514 (quoting Nogales 2022b, Example 3).
- **Source statement**: For $(X_1, X_2) \mid \theta \sim N_2\!\left(\binom{\theta}{\theta}, \sigma^2 \begin{pmatrix} 1 & \rho \\ \rho & 1 \end{pmatrix}\right)$ and prior $Q = N(\mu, \tau^2)$, the posterior predictive conditional distribution of $X_2$ given $X_1 = x_1$ and sample $x' = (x'_1, \dots, x'_n)$ is stated to be $N((1 - \rho_1)m_1(x') + \rho_1 x_1,\, \sigma_1^2(1 - \rho_1^2))$ with
  $$\rho_1 = -\frac{a_n + \frac{1 - \rho}{1 + \rho}}{a_n - \frac{1 - \rho}{1 + \rho}}\rho,\qquad \sigma_1^2 = \frac{a_n}{a_n - \frac{1 - \rho}{1 + \rho}}\sigma^2,\qquad m_1(x') = \frac{s_1(x') + (1 + \rho)\frac{\sigma^2}{\tau^2}\mu}{2(1 - \rho_1)(1 + \rho)^2\sigma^2 a_n},$$
  where $a_n = 2(n + 1)(1 + \rho) + \sigma^2/\tau^2$ and $s_1(x') = \sum_{i=1}^n (x'_{i1} + x'_{i2})$.
- **Note**: Completing the square in the conjugate Gaussian exponent yields the posterior $\theta \mid x' \sim N(m_{\mathrm{post}}(x'),\, v_{\mathrm{post}})$ with
  $$v_{\mathrm{post}} = \frac{\sigma^2 \tau^2 (1 + \rho)}{2n \tau^2 + \sigma^2 (1 + \rho)},\qquad m_{\mathrm{post}}(x') = \frac{\tau^2 s_1(x') + \sigma^2(1 + \rho)\mu}{2n \tau^2 + \sigma^2(1 + \rho)},$$
  and therefore the posterior predictive joint distribution of $(X_1, X_2)$ given $x'$ is bivariate normal with equal marginal means $m_{\mathrm{post}}(x')$, marginal variances $\sigma_{\mathrm{pred}}^2 = \sigma^2 + v_{\mathrm{post}}$, and correlation $\rho_{\mathrm{pred}} = (\rho \sigma^2 + v_{\mathrm{post}}) / (\sigma^2 + v_{\mathrm{post}})$ (which is strictly positive whenever $\rho \ge 0$, whereas the displayed $\rho_1$ has the opposite sign and denominator). In addition, the displayed $m_1(x')$ has an extraneous factor of $2(1 - \rho_1)(1 + \rho)^2\sigma^2$ in the denominator.
- **Counterexample (`Papers.arxiv_2206_12379.bivNormPaperCondMean_ne_predCondMean`, `not_ae_extendedJointMeasure_condDistrib_eq_bivNormPaperGaussian`)**: At $\mu = 0$, $\sigma = 1$, $\tau = 1$, $\rho = 0$, and $n = 1$, we have $a_1 = 5$, $\rho_1 = 0$, $\sigma_1^2 = 5/4$, and displayed conditional mean $s_1(x') / 10$ (which vanishes at $x'_0 = ((0, 0))$ and $x_1 = 4$, independent of $x_1$). In fact, the posterior given $x'$ is $N(s_1(x') / 3, 1 / 3)$, the predictive correlation is $\rho_{\mathrm{pred}} = 1 / 4$, and the true conditional mean is $(s_1(x') + x_1) / 4$ (which equals $1 \ne 0$ at $x'_0 = ((0, 0))$ and $x_1 = 4$). Moreover, `not_ae_extendedJointMeasure_condDistrib_eq_bivNormPaperGaussian` proves that the displayed Gaussian kernel cannot agree with the true regular conditional distribution even up to arbitrary null sets.
- **Amended formula (`bivNormPredVar`, `bivNormPredCorr`, `bivNormPredCondMean`, `bivNormPredCondVar`, `bivNormBayesCondDensity_ae_eq`)**: The true posterior predictive conditional distribution of $X_2$ given $X_1 = x_1$ and $x'$ is
  $$N\!\left(m_{\mathrm{post}}(x') + \rho_{\mathrm{pred}}\,(x_1 - m_{\mathrm{post}}(x')),\; \sigma_{\mathrm{pred}}^2(1 - \rho_{\mathrm{pred}}^2)\right),$$
  where $m_{\mathrm{post}}(x') = \dfrac{\tau^2 s_1(x') + \sigma^2(1 + \rho)\mu}{2n \tau^2 + \sigma^2(1 + \rho)}$, $\sigma_{\mathrm{pred}}^2 = \sigma^2 + \dfrac{\sigma^2 \tau^2(1 + \rho)}{2n \tau^2 + \sigma^2(1 + \rho)}$, and $\rho_{\mathrm{pred}} = \dfrac{\rho \sigma^2 + v_{\mathrm{post}}}{\sigma^2 + v_{\mathrm{post}}}$.

---

### Minor Typographical Corrections in Proposition 1

In Section 2, Proposition 1 (`Framework.lean`), two minor typographical slips in the source display are corrected in the formalized statements:

1. In the prefix-consistency pushforward $\Pi_{\mathbb{N}}^{(\pi'_{(n),\mathbb{N}},\, \pi_{1,\mathbb{N}},\, q_{\mathbb{N}})} = \Pi_n$, the middle projection is $\pi_{\mathbb{N}}$ (the full test observation $x = (x_1, x_2) \in \Omega_1 \times \Omega_2$) rather than $\pi_{1,\mathbb{N}}$ (`Papers.arxiv_2206_12379.map_prefix_test_param_extendedJointMeasure`).
2. In the final conditional-distribution identity $\Pi_m^{q_m \mid \pi_m = x} = R^*_{1, x'}$, the conditioning variable on the right-hand side is $x$ rather than $x'$ (`Papers.arxiv_2206_12379.condDistrib_projParam_projTest_extendedJointMeasure`). Standard Borel space hypotheses are also stated explicitly where regular conditional distributions are formed.

## Source & Attribution

- **Title**: *The Bayes Estimator of a Conditional Density: Consistency*
- **Author(s)**: Agustín G. Nogales
- **Copyright**: Copyright © 2022 Agustín G. Nogales (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.12379 (`arXiv:2206.12379v1`); arXiv `math.ST` (24 June 2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

All definitions, propositions, lemmas, main consistency theorems, and concrete conjugate examples in `arXiv:2206.12379v1` are formalized inside `namespace Papers.arxiv_2206_12379`:

- **Section 2 & Appendix (`Framework.lean`)**: Bayesian statistical experiments, prior predictive and posterior predictive Markov kernels, finite-sample quadratic Bayes optimality for posterior predictive event probabilities, i.i.d. product experiments $\Pi_m = Q \otimes R^m$ for both $m \in \mathbb{N}$ and $m = \mathbb{N}$, and all 11 projection/conditional-distribution identities of Proposition 1.
- **Section 3 & Section 4 (`ConditionalDensity.lean`, `FiniteSampleOptimality.lean`)**: Conditional densities $f_\theta^{X_2 \mid X_1 = x_1}$, Bayes conditional density estimators $(f^*_{m, x'})^{X_2 \mid X_1 = x_1}$, auxiliary space $(\Omega_2 \times (\Omega_1 \times \Omega_2)^{\mathbb{N}} \times (\Omega_1 \times \Omega_2) \times \Theta, \mu_2 \times \Pi_{\mathbb{N}})$, and both parts of Lemma 1 (Equations (6)–(9)). In `FiniteSampleOptimality.lean`, finite-sample Bayes optimality is proved for event-wise quadratic loss (`postPredCondEventProb_sq_error_le`), supremum-outside-expectation quadratic loss (`iSup_postPredCondEventProb_sq_error_le`), and general integrated $L^2(\mu_2 \times \Pi_n)$ conditional-density loss (`postPredCondDensity_L2_error_le`), while a 3-point counterexample refutes the unguarded general squared-$L^1$ and squared total variation finite-sample optimality statements in lines 183–194 and 214–225 (see `## Formalization Notes`).
- **Section 3 Main Theorem (`DoobIdentifiability.lean`, `Consistency.lean`)**: Doob's posterior consistency theorem on standard Borel spaces (`exists_measurable_consistentEstimator`), Lévy's upward martingale convergence Equations (10)–(13), Scheffé's theorem connecting $L^1$ and total variation distance, and **Theorem 1** (`theorem_1_consistency`) for arbitrary nonzero $\sigma$-finite dominating measures $\mu_1$ and $\mu_2$:
  - **(a)** convergence to $0$ of the $L^1$ and squared-$L^1$ Bayes risks of $(f^*_{n, x'_{(n)}})^{X_2 \mid X_1 = x_1}$ (Equations (12) and (5));
  - **(b)** convergence to $0$ of the total variation and squared total variation Bayes risks of the posterior predictive conditional distribution (Equations (13) and (4));
  - **(c)** almost-everywhere convergence $(f^*_{n, x'_{(n)}})^{X_2 \mid X_1 = x_1}(t) \to f_\theta^{X_2 \mid X_1 = x_1}(t)$ under $\mu_2 \times (R_\theta^{\mathbb{N}} \times R_\theta)$ for $Q$-almost every $\theta \in \Theta$.
- **Section 5 Examples (`ExponentialCoinModels.lean`, `GaussianModel.lean`, `Examples.lean`)**: Exact conjugate posterior predictive formulas, parameter identifiability, full risk consistency (`expGamma_theorem_1_consistency`, `coin_theorem_1_consistency`, `bivNorm_theorem_1_consistency`), and closed-form almost-everywhere convergence (`expGamma_closedForm_condDensity_tendsto_ae`, `coin_closedForm_condPMF_tendsto_ae`, `bivNorm_closedForm_condDensity_tendsto_ae`) for all three models, together with amended formulas and counterexamples for the displayed formulas in Examples 2 and 3 (see `## Formalization Notes`).

## Module Guide

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2206_12379.lean` | Top-level module re-exporting all formalization leaves |
| `Papers/arxiv_2206_12379/DoobIdentifiability.lean` | Standard Borel Doob consistency, prefix filtration martingale convergence, Scheffé's theorem, bounded $L^1 \implies L^2$ |
| `Papers/arxiv_2206_12379/Framework.lean` | Bayesian experiments, posterior predictive kernels, finite-sample quadratic Bayes optimality, Proposition 1 |
| `Papers/arxiv_2206_12379/ConditionalDensity.lean` | Conditional densities, Bayes conditional density estimator, measure rescaling invariance, Lemma 1 (Eqs. (6)–(9)) |
| `Papers/arxiv_2206_12379/FiniteSampleOptimality.lean` | Finite-sample Bayes optimality & 3-point counterexample for squared $L^1$ / squared TV loss (Section 3) |
| `Papers/arxiv_2206_12379/Consistency.lean` | Martingale convergence (Eqs. (10)–(13)) and Theorem 1(a)–(c) (`theorem_1_consistency`) |
| `Papers/arxiv_2206_12379/ExponentialCoinModels.lean` | Example 1 (Exponential–Gamma) and Example 2 (Coin-tossing Beta–Bernoulli + repaired PMF & counterexample) |
| `Papers/arxiv_2206_12379/GaussianModel.lean` | Example 3 (Bivariate normal with normal prior + repaired predictive Gaussian parameters & counterexample) |
| `Papers/arxiv_2206_12379/Examples.lean` | Instantiations of Theorem 1 and closed-form a.e. convergence on Examples 1, 2, and 3 |
