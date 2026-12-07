# Consistency of the Bayes Estimator of a Regression Curve (`arXiv:2207.09573`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record six statement discrepancies encountered in the compiled LaTeX source (`main.tex`, `arXiv:2207.09573`, version `v1`, submitted 2022-07-19) during formalization, together with genuine-carrier counterexamples and sharp amended formulations proved under standard Lean axioms.

### 1. Section 2, Proposition 1 (lines 174 and 178): Finite-Prefix Projection Coordinates and Subscript Typo

- **Source statement** (`main.tex`, line 174):
  $$\Pi_{\mathbb{N}}^{(\pi'_{(n),\mathbb{N}}, \pi_{1,\mathbb{N}}, q_{\mathbb{N}})} = \Pi_n.$$
- **Note**: The projection $(\pi'_{(n),\mathbb{N}}, \pi_{1,\mathbb{N}}, q_{\mathbb{N}})$ takes values in $(\Omega_1 \times \Omega_2)^n \times \Omega_1 \times \Theta$, omitting the $x_2 \in \Omega_2$ coordinate of $\pi_{\mathbb{N}} = (\pi_{1,\mathbb{N}}, \pi_{2,\mathbb{N}})$, whereas $\Pi_n$ is a probability measure on $(\Omega_1 \times \Omega_2)^n \times (\Omega_1 \times \Omega_2) \times \Theta$. In addition, line 178 prints $\Pi_m^{q_m \mid \pi_m = x} = R^*_{1, x'}$ with a primed subscript $x'$ instead of $x$.
- **Counterexample & repair** (`JointExperiment.lean`, `Errata/Discrepancy1.lean`):
  - `discrepancy1_counterexample` exhibits $\Omega_1 = \mathrm{Unit}$, $\Omega_2 = \mathrm{Bool}$, $\Theta = \mathrm{Unit}$ with $R(\star) = \delta_{(\star, \mathrm{true})}$, showing that the pushforward along $(\pi'_{(n),\mathbb{N}}, \pi_{1,\mathbb{N}}, q_{\mathbb{N}})$ does not match $\Pi_n$ even after embedding $x_1 \mapsto (x_1, \mathrm{false})$.
  - Including the full future pair $\pi_{\mathbb{N}}$ yields $\Pi_{\mathbb{N}}^{(\pi'_{(n),\mathbb{N}}, \pi_{\mathbb{N}}, q_{\mathbb{N}})} = \Pi_n$ (`map_piInf_prefix_obs_param`, `piInf_map_projFin`), while keeping $\pi_{1,\mathbb{N}}$ matches the corresponding marginal $\Pi_n^{(\pi'_n, \pi_{1,n}, q_n)}$ (`map_piInf_prefix_obs1_param`, `piInf_map_projFinFst`). Line 178 is formalized with the unprimed subscript $R^*_{1, x}$ (`condDistrib_piFin_param_given_obs`, `condDistrib_piInf_param_given_obs`).

### 2. Section 3, Intermediate Claim (lines 275–282): Pointwise-in-$x_1$ Posterior Regression Convergence

- **Source statement** (`main.tex`, lines 275–282): Under standard Borel spaces $(\Omega_1, \mathcal{A}_1)$, $(\Theta, \mathcal{T})$ and an identifiable kernel $\{R_\theta : \theta \in \Theta\}$, the preprint states that *for every* $x_1 \in \Omega_1$,
  $$\lim_n E_{(R_{n, x'_{(n)}}^*)^R}(p_2 \mid p_1 = x_1) = E_\theta(X_2 \mid X_1 = x_1), \quad R_\theta^{\mathbb{N}}\text{-a.e.}$$
  for $Q$-almost every $\theta$.
- **Note**: A conditional distribution $R_\theta^{p_2 \mid p_1 = x_1}$ is only uniquely determined $R_\theta^{p_1}$-almost everywhere in $x_1$. At a single point $x_1 \in \Omega_1$ where $R_{\theta_0}^{p_1}(\{x_1\}) = 0$ on a $Q$-atom $Q(\{\theta_0\}) > 0$, conditioning on $X_1 = x_1$ in the posterior predictive distribution restricts the posterior to parameters $\theta' \neq \theta_0$ that put mass on $x_1$, so the posterior weights can oscillate persistently along an $R_{\theta_0}^{\mathbb{N}}$-random walk.
- **Counterexample & repair** (`Consistency.lean`, `Errata/Discrepancy2Counterexample.lean`, `Errata/Discrepancy2Consistency.lean`):
  - `discrepancy2_counterexample` constructs $\Theta = \mathrm{Fin}\,3$ with uniform prior $Q$, $\Omega_1 = \mathrm{Fin}\,3$, and an injective Markov kernel with bounded response $|X_2| \le 2$ such that at $\theta = 0$ ($Q(\{0\}) = 1/3$) and $x_1 = 2$, the posterior predictive regression curve equals $1 + 1 / (1 + 2^{S_n})$ along a symmetric simple random walk $S_n$ and fails to converge $R_0^{\mathbb{N}}$-almost surely.
  - Replacing "for every $x_1 \in \Omega_1$" by "$(Q \otimes R^{p_1})$-almost every $(\theta, x_1)$" (equivalently $R_\theta^{p_1}$-almost every $x_1$ for $Q$-almost every $\theta$, and $\Pi_{\mathbb{N}}$-almost surely) restores the exact conclusion (`tendsto_ae_posteriorRegCurve_compProd`, `bayesRegEstFin_strong_consistency`).

### 3. Section 4, Example 1 (lines 336–343): Second-Moment Integrability Hypothesis

- **Source statement** (`main.tex`, lines 336–343): Example 1 takes $P_\theta^{X_1} = G(1, \theta^{-1})$, $P_\theta^{X_2 \mid X_1 = x_1} = G(1, (\theta x_1)^{-1})$, and $Q = G(1, \lambda^{-1})$ ($\theta, \lambda > 0$), with joint density $f_\theta(x_1, x_2) = \theta^2 x_1 e^{-\theta x_1(1 + x_2)} \mathbf{1}_{(0,\infty)^2}(x_1, x_2)$, and invokes Theorem 1 to deduce strong consistency of $m_n^*(x', x_1) = \frac{\lambda + x_1 + \sum_{i=1}^n x'_{i1}(1 + x'_{i2})}{(2n + 1)x_1}$.
- **Note**: Because $E_\theta[X_2 \mid X_1 = x_1] = (\theta x_1)^{-1}$ and $X_1 \sim \mathrm{Exp}(\theta)$ has density $\theta e^{-\theta x_1}$, $\int_0^\infty x_1^{-1} \theta e^{-\theta x_1}\,dx_1 = \infty$. Hence neither $X_2$ nor $X_2^2$ is $P_\theta$-integrable for any $\theta > 0$, so Theorem 1's finite-prior-second-moment hypothesis is not satisfied.
- **Witness & direct proof** (`Errata/Example1.lean`):
  - `isProbabilityMeasure_gammaJointMeasure`, `not_integrable_snd_gammaJointMeasure`, and `not_integrable_sq_snd_gammaJointMeasure` verify that $f_\theta$ defines a probability measure while $X_2, X_2^2 \notin L^1(P_\theta)$.
  - `tendsto_ae_gammaEx1Est` proves strong consistency directly by applying the strong law of large numbers to the integrable sufficient statistic $X_1(1 + X_2)$, which has finite mean $2/\theta$.

### 4. Section 4, Example 2 (lines 345–364): Closed-Form Beta Posterior Predictive Formula

- **Source statement** (`main.tex`, lines 356–360): With $Q = \mathrm{Unif}(0, 1)$ and $f_\theta(k_1, k_2)$ equal to $\theta(1-\theta)$ for $k_2 = 0$, $(1-\theta)^2$ for $(k_1, k_2) = (0, 1)$, and $\theta^2$ for $(k_1, k_2) = (1, 1)$, the preprint writes
  $$m_n^*(k', k_1) = \begin{cases} \dfrac{n_{+0}(k') + 2n_{01}(k') + 1}{2n + n_{+0}(k') + 2n_{01}(k') + 3} & \text{if } k_1 = 0, \\[1ex] \dfrac{n_{+0}(k') + 2n_{01}(k') + 1}{2n + n_{+0}(k') + 2n_{01}(k') + 4} & \text{if } k_1 = 1. \end{cases}$$
- **Note**: Integrating the conjugate $\mathrm{Beta}(a + 1, b + 1)$ posterior (where $a = n_{+0}(k') + 2n_{11}(k')$ and $b = n_{+0}(k') + 2n_{01}(k')$, with $a + b = 2n$) against the predictive likelihood yields $(b + 2)/(a + b + 3) = (n_{+0}(k') + 2n_{01}(k') + 2)/(2n + 3)$ for $k_1 = 0$ and $(a + 2)/(a + b + 3) = (n_{+0}(k') + 2n_{11}(k') + 2)/(2n + 3)$ for $k_1 = 1$. At $n = 0$, symmetry gives $2/3$ for both $k_1 = 0$ and $k_1 = 1$, whereas the printed formula gives $1/3$ and $1/4$.
- **Counterexample & repair** (`Errata/Example2.lean`): `discrepancy4_counterexample` verifies the $n = 0$ discrepancy ($2/3$ vs $1/3$ and $1/4$), `repairedEx2Est_eq_condDistrib` establishes the exact closed form for all $n \in \mathbb{N}$, and `ex2Coin_strong_consistency` deduces strong consistency from Theorem 1.

### 5. Section 4, Example 3 (lines 369–402): Bivariate Normal Posterior Predictive Slope and Mean

- **Source statement** (`main.tex`, lines 392–395): For $(X_1, X_2) \sim N_2((\theta, \theta), \sigma^2 \begin{psmallmatrix} 1 & \rho \\ \rho & 1 \end{psmallmatrix})$ and $Q = N(\mu, \tau^2)$, the preprint writes $E_{(R_{n,x'}^*)^R}(p_2 \mid p_1 = x_1) = (1 - \rho_1) m_1(x') + \rho_1 x_1$ with
  $$\rho_1 = -\frac{a_n(\rho, \sigma, \tau) + \frac{1-\rho}{1+\rho}}{a_n(\rho, \sigma, \tau) - \frac{1-\rho}{1+\rho}} \cdot \rho, \qquad m_1(x') = \frac{s_1(x') + (1+\rho)\frac{\sigma^2}{\tau^2}\mu}{2(1-\rho_1)(1+\rho)^2\sigma^2 a_n(\rho, \sigma, \tau)},$$
  where $a_n(\rho, \sigma, \tau) = 2(n+1)(1+\rho) + \sigma^2/\tau^2$.
- **Note**: Marginalizing $\theta \sim N(\mu_n(x'), v_n^2)$ where $v_n^2 = (2n / (\sigma^2(1+\rho)) + \tau^{-2})^{-1}$ and $\mu_n(x') = v_n^2(s_1(x')/(\sigma^2(1+\rho)) + \mu/\tau^2)$ gives a bivariate normal posterior predictive distribution with covariance $\sigma^2 \begin{psmallmatrix} 1 & \rho \\ \rho & 1 \end{psmallmatrix} + v_n^2 \begin{psmallmatrix} 1 & 1 \\ 1 & 1 \end{psmallmatrix}$, whose conditional expectation of $X_2$ given $X_1 = x_1$ is $(1 - \rho_{1,n})\mu_n(x') + \rho_{1,n} x_1$ with $\rho_{1,n} = (\rho \sigma^2 + v_n^2)/(\sigma^2 + v_n^2) \in (-1, 1)$. At $n = 0, \mu = 0, \sigma = 1, \tau = 1, \rho = 1/2$, the true slope is $3/4$ whereas the printed formula gives $-13/22$.
- **Counterexample & repair** (`Errata/Example3Gaussian.lean`): `discrepancy5_counterexample` checks the $n = 0$ discrepancy ($3/4$ vs $-13/22$), `repairedEx3Est_ae_eq_condExp` proves the exact general-$n$ conditional expectation identity, and `ex3BivarNorm_strong_consistency` deduces strong consistency from Theorem 1.

### 6. Section 5, Appendix (lines 474–475): Squared Total-Variation Bayes Optimality Inequality

- **Source statement** (`main.tex`, lines 474–475):
  $$\int_{\Omega \times \Theta} \sup_{A \in \mathcal{A}} |(P_\omega^*)^P(A) - P_\theta(A)|^2\,d\Pi(\omega, \theta) \le \int_{\Omega \times \Theta} \sup_{A \in \mathcal{A}} |M(\omega, A) - P_\theta(A)|^2\,d\Pi(\omega, \theta).$$
- **Note**: For a fixed event $A \in \mathcal{A}$, $(P_\omega^*)^P(A) = E_{P_\omega^*}[P_\theta(A)]$ minimizes $\theta$-expected squared error, so integrating over $A$ or summing over a countable measurable partition preserves Bayes optimality. However, when $|\Theta| \ge 3$ with asymmetric posterior weights, the posterior predictive measure $(P_\omega^*)^P$ is the $\ell_1$-barycenter rather than the $\ell_1^2$-Fréchet mean on the probability simplex, so moving $\sup_{A \in \mathcal{A}}$ inside the square can reverse the inequality.
- **Counterexample & repair** (`Appendix.lean`, `Errata/AppendixTV.lean`):
  - `discrepancy6_counterexample` constructs $\Theta = \mathrm{Fin}\,3$ with prior $(2/5, 2/5, 1/5)$ and $\Omega = \mathrm{Fin}\,4$, exhibiting a Markov kernel $M$ whose expected squared total-variation risk is strictly smaller than that of $(P_\omega^*)^P$ by $378 / 3125000$.
  - `integral_sq_sub_posteriorPredictive_event_le` (eventwise squared error) and `integral_tsum_sq_sub_posteriorPredictive_le` (countable-partition $\ell^2$ risk) formalize the valid Bayes optimality inequalities.

## Source & Attribution

- **Title**: *Consistency of the Bayes Estimator of a Regression Curve*
- **Author(s)**: Agustin G. Nogales
- **Copyright**: Copyright © 2022 Agustin G. Nogales (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.09573 (`arXiv:2207.09573v1`, version `v1`, submitted 2022-07-19); arXiv math.ST (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes Agustin G. Nogales's preprint *Consistency of the Bayes Estimator of a Regression Curve* (`arXiv:2207.09573`, `v1`) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All constructions and theorems are formulated directly on Mathlib's `MeasureTheory.Measure` and `ProbabilityTheory.Kernel` carriers together with `PaperLib.Statistics.Bayesian.DoobConsistency` (which provides finite and infinite i.i.d. product sampling Markov kernels and Doob's tail identifiability and posterior consistency theorem on standard Borel parameter spaces).

## Scope

- **Coverage**: All formalizable definitions, propositions, lemmas, theorems, examples, and appendix results across Sections 2, 3, 4, and 5 (Appendix) of `main.tex` are formalized. Six minor statement discrepancies in the preprint are documented in `## Formalization Notes` alongside genuine-carrier counterexamples and sharp amended theorems.

## Module Structure

- `Papers/arxiv_2207_09573.lean`: Root export module importing all submodules below.
- `Papers/arxiv_2207_09573/Appendix.lean`: Section 5 (Appendix) — Markov kernels (`kernelImage`, `kernelComp`, `rvKernel`), regular conditional distributions (`condDistrib_compProd_eq`), Bayesian experiments (`bayesJoint`, `priorPredictive`, `posteriorKernel`, `posteriorPredictive`), Bayes density formulas (`posterior_withDensity_eq`, `posteriorPredictive_withDensity_eq`), and squared-error Bayes optimality of posterior predictive expectations (`integral_sq_sub_posteriorPredictiveMean_le`, `integral_sq_sub_posteriorPredictive_event_le`).
- `Papers/arxiv_2207_09573/Framework.lean`: Section 2 (Part I) — Image Bayesian statistical experiment of $(X_1, X_2)$ (`imageKernel`, `map_fst_imageKernel`, `condDistrib_imageKernel_ae_eq`), finite $n$-sample and countable i.i.d. sample kernels (`sampleKernelFin`, `sampleKernelInf`), joint parameter-sample distributions (`jointSampleFin`, `jointSampleInf`), prior predictive distributions (`priorPredFin`, `priorPredInf`), posterior kernels (`posteriorFin`, `posteriorInf`), and posterior predictive kernels (`postPredFin`, `postPredInf`, `postPredSampleFin`, `postPredSampleInf`).
- `Papers/arxiv_2207_09573/JointExperiment.lean`: Section 2 (Part II) — Joint experiment probability spaces $\Pi_n$ and $\Pi_{\mathbb{N}}$ (`piFin`, `piInf`), coordinate and prefix projections, Fubini–Tonelli integration formulas, and all 11 marginal and conditional distribution identities of Proposition 1.
- `Papers/arxiv_2207_09573/Consistency.lean`: Section 3 — Sampling and posterior predictive regression curves (`regCurve`, `jointParamRegCurve`, `bayesRegEstFin`, `bayesRegEstInf`), Lemma 1(i)–(ii) (`bayesRegEstFin_ae_eq_condExp`, `bayesRegEstInf_ae_eq_condExp`) and Equation (14) (`regExpFin_disintegration_eq`), Lévy upward almost-sure and $L^1$ convergence (`tendsto_ae_bayesRegEstFin_bayesRegEstInf`, `tendsto_eLpNorm_one_bayesRegEstFin_bayesRegEstInf`), and Theorem 1(i)–(iii) (`bayesRegEstFin_bayes_optimality`, `bayesRegEstFin_strong_consistency`, `tendsto_bayesRisk_bayesRegEstFin`).
- `Papers/arxiv_2207_09573/Errata/Discrepancy1.lean`: Section 2, Proposition 1 — counterexample (`discrepancy1_counterexample`) and repaired finite-prefix projections (`piInf_map_projFin`, `piInf_map_projFinFst`).
- `Papers/arxiv_2207_09573/Errata/Discrepancy2Counterexample.lean` & `Papers/arxiv_2207_09573/Errata/Discrepancy2Consistency.lean`: Section 3 — counterexample to pointwise-in-$x_1$ posterior regression convergence on a $Q$-atom (`discrepancy2_counterexample`) and repaired $(Q \otimes R^{p_1})$-almost-every $(\theta, x_1)$ strong consistency (`tendsto_ae_posteriorRegCurve_compProd`).
- `Papers/arxiv_2207_09573/Errata/Example1.lean`: Section 4, Example 1 — Gamma–exponential joint density (`gammaJointMeasure`), non-integrability of $X_2$ and $X_2^2$ (`not_integrable_snd_gammaJointMeasure`, `not_integrable_sq_snd_gammaJointMeasure`), and direct strong-law consistency of the Bayes regression estimator (`tendsto_ae_gammaEx1Est`).
- `Papers/arxiv_2207_09573/Errata/Example2.lean`: Section 4, Example 2 — Bernoulli–Beta coin-tossing model (`ex2CoinKernel`), closed-form Beta posterior predictive conditional probability (`repairedEx2Est_eq_condDistrib`), discrepancy check (`discrepancy4_counterexample`), and strong consistency (`ex2Coin_strong_consistency`).
- `Papers/arxiv_2207_09573/Errata/Example3Gaussian.lean`: Section 4, Example 3 — bivariate normal regression model (`bivarNormKernel`), closed-form Gaussian posterior predictive regression curve (`repairedEx3Est_ae_eq_condExp`), discrepancy check (`discrepancy5_counterexample`), and strong consistency (`ex3BivarNorm_strong_consistency`).
- `Papers/arxiv_2207_09573/Errata/AppendixTV.lean`: Section 5 (Appendix) — finite counterexample (`discrepancy6_counterexample`) to supremum-over-events squared total-variation Bayes optimality and repaired countable-partition $\ell^2$ Bayes optimality (`integral_tsum_sq_sub_posteriorPredictive_le`).
