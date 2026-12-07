# On a Framework of Data Assimilation for Neuronal Networks (`arXiv:2206.02986v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical framework, asymptotic statistical theory, Bayesian
well-posedness analysis, assimilation algorithms, biophysical neuronal-hemodynamic models, and
sharpness counterexamples of *On a framework of data assimilation for neuronal networks*
(`arXiv:2206.02986v1`). All declarations live in `namespace Papers.arxiv_2206_02986` and are
proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero
external megatheorem axioms and zero unproved conjecture hypotheses.

## Formalization Notes

The notes below record mathematical statement discrepancies and formalization notes identified while
formalizing Wenyong Zhang, Boyu Chen, Jianfeng Feng, and Wenlian Lu, *"On a framework of data
assimilation for neuronal networks"*, `arXiv:2206.02986v1` (`arXiv math.DS`, submitted 2022-06-06;
compiled source `On_a_framework_of_data_assimilation_for_neuronal_networks.tex`).
Every statement repair below is accompanied by a machine-checked counterexample on canonical
probability and measure-theoretic carriers satisfying the standing hypotheses of the paper, together
with the corresponding amended theorem proved under standard Lean axioms.

---

### 1. Local Identifiability of Maximum Likelihood Score Roots (Theorem 1, S3 Appendix, `arXiv:2206.02986v1`)

- **Source location**:
  `On_a_framework_of_data_assimilation_for_neuronal_networks.tex`, lines 506–552 (`(R1)`–`(R4)`,
  Theorem 1) and lines 810–907 (S3 Appendix), in `arXiv:2206.02986v1`.
- **Source statement**:
  Under conditions `(R1)`–`(R4)`, any solution $\hat{h}_{n,m}$ of the score equation
  $\partial_h L_{n,m}(h) = 0$ converges in probability to the true hyperparameter
  $\tilde{h}$ as $n, m \to \infty$.
- **Note**:
  Conditions `(R1)`–`(R4)` impose $C^3$ regularity, integrable derivative envelopes, a third-order
  log-derivative envelope, uniform positive Fisher information at $\tilde{h}$, and vanishing
  Hellinger misspecification, but do not impose global identifiability of $h \mapsto p_m(h, \cdot)$
  or restrict $\hat{h}_{n,m}$ to a local neighborhood of $\tilde{h}$. As in classical Cramér
  maximum likelihood theory, a periodic or multimodal likelihood family can satisfy `(R1)`–`(R4)`
  globally while admitting distant score roots (and even global likelihood maximizers) bounded away
  from $\tilde{h}$.
- **Machine-checked counterexample**:
  `Papers.arxiv_2206_02986.theorem_1_unlocalized_counterexample`
  (`Papers/arxiv_2206_02986/Counterexamples.lean`) constructs a smooth $1$-periodic three-component
  Cauchy mixture density `periodicMixturePdf` on $\mathbb{R}$ satisfying `(R1)`–`(R4)` globally on
  $(-2, 2)$ around $\tilde{h} = 0$ (strict positivity, unit Lebesgue integral, $C^3$ smoothness,
  integrable first- and second-derivative envelopes, uniform third log-derivative bound, uniform
  Fisher information lower bound, finite fourth score moment, and zero Hellinger misspecification),
  yet for every sample realization $Y$ there exists a global minimizer and exact score root
  $\hat{h}_{n,m}(Y) \in (1/2, 3/2) \subset (-2, 2)$ satisfying $|\hat{h}_{n,m}(Y) - 0| > 1/2$.
- **Amended formalization**:
  `Papers.arxiv_2206_02986.mleHyperparam_tendstoInProbability`
  (`Papers/arxiv_2206_02986/AsymptoticConsistency.lean`) establishes consistency in probability for
  any estimator sequence $\hat{h}_{n,m}$ that solves $\partial_h L_{n,m}(\hat{h}_{n,m}) = 0$ and is
  localized to $|\hat{h}_{n,m} - \tilde{h}| \le \delta$ with probability tending to $1$ on a
  neighborhood where the third-order Taylor remainder is strictly dominated by the limiting Fisher
  information $K_\infty$.

---

### 2. Uniform $L^2$ Bound on the Second Log-Likelihood Derivative (S3 Appendix, `arXiv:2206.02986v1`)

- **Source location**:
  `On_a_framework_of_data_assimilation_for_neuronal_networks.tex`, lines 506–547 (`(R1)`–`(R3)`)
  and lines 851–907 (Bartlett identity, S3 Appendix), in `arXiv:2206.02986v1`.
- **Source argument**:
  In `S3 Appendix`, the Hellinger-$L^2$ expectation inequality
  (`abs_integral_mul_sub_le_two_mul_hellingerDist`) and Chebyshev's inequality are applied to
  $f(y) = \partial_h^2 \log p_m(\tilde{h}, y)$ to show that the sample average of
  $\partial_h^2 \log p_m(\tilde{h}, Y_i)$ under $p_m^{\mathrm{true}}$ concentrates around
  $-K_m(\tilde{h}) \to -K_\infty$.
- **Note**:
  Both the Hellinger-$L^2$ expectation lemma and the $L^2$ weak law of large numbers require
  $\int (\partial_h^2 \log p_m(\tilde{h}, y))^2 p_m(\tilde{h}, y)\,d\nu(y)$ and
  $\int (\partial_h^2 \log p_m(\tilde{h}, y))^2 p_m^{\mathrm{true}}(y)\,d\nu(y)$ to be uniformly
  bounded. In the identity
  $$\partial_h^2 \log p_m = \frac{\partial_h^2 p_m}{p_m} - (\partial_h \log p_m)^2,$$
  condition `(R3)` controls $\int (\partial_h \log p_m)^4 p_m\,d\nu$, whereas condition `(R2)` only
  bounds $|\partial_h^2 p_m|$ in $L^1(\nu)$ and does not prevent
  $(\partial_h^2 p_m / p_m)^2 p_m = (\partial_h^2 p_m)^2 / p_m$ from having infinite integral in
  the tails.
- **Machine-checked counterexample**:
  `Papers.arxiv_2206_02986.s3_secondDeriv_log_not_memLp_two_counterexample`
  (`Papers/arxiv_2206_02986/GaussianLocationModel.lean`) exhibits an explicit smooth positive
  normalized Gaussian scale-location mixture `s3ScaleMixturePdf` on $\mathbb{R}$ satisfying `(R1)`
  ($C^3$ smoothness, positivity, unit integral), `(R2)` (integrable $L^1$ envelopes `fDom`, `gDom`
  for $\partial_h p$ and $\partial_h^2 p$ and a uniform third log-derivative envelope $H$ integrable
  against $p(0, \cdot)$), and `(R3)` at $\tilde{h} = 0$ (positive Fisher information and finite
  fourth score moment) for which $\int (\partial_h^2 \log p(0, y))^2 p(0, y)\,dy = +\infty$.
- **Amended formalization**:
  `Papers.arxiv_2206_02986.abs_integral_secondDeriv_log_add_fisherInfo_le` and
  `Papers.arxiv_2206_02986.mleHyperparam_tendstoInProbability`
  (`Papers/arxiv_2206_02986/AsymptoticConsistency.lean`) include the explicit uniform $L^2$ bound
  on $\partial_h^2 \log p_m(\tilde{h}, \cdot)$ under both $p_m(\tilde{h}, \cdot)$ and
  $p_m^{\mathrm{true}}$, together with the mean-convergence hypothesis `hH_tendsto`
  ($\int H(y) p_m^{\mathrm{true}}(y)\,d\nu \to \int H(y) p_{\lim}(y)\,d\nu$) that makes `(R2)`'s
  $\mathbb{E}_Y[H(Y)] < \infty$ well-posed when $Y_i \sim p_m^{\mathrm{true}}$ varies with $m$.

---

### 3. Signed Error and $\sqrt{n}\,\varepsilon(m_n) \to 0$ Misspecification Rate in Asymptotic Normality (Theorem 1, S3 Appendix, `arXiv:2206.02986v1`)

- **Source location**:
  `On_a_framework_of_data_assimilation_for_neuronal_networks.tex`, lines 549–552 (Theorem 1)
  and lines 906–922 (S3 Appendix), in `arXiv:2206.02986v1`.
- **Source statement**:
  The concluding display of `S3 Appendix` (line 920) writes $\sqrt{N}|\hat{h}_{N, m_N} - \tilde{h}|$
  with an absolute value while asserting convergence in distribution to a centered normal law
  $\mathcal{N}(0, K^{-1})$ under $\varepsilon(m) \to 0$ as $m \to \infty$.
- **Note**:
  1. Because $\sqrt{n}|\hat{h}_n - \tilde{h}| \ge 0$ everywhere, its pushforward law is supported on
     $[0, \infty)$ and cannot converge weakly to $\mathcal{N}(0, v)$ for any $v > 0$ (which assigns
     mass $1/2$ to $(-\infty, 0)$).
  2. Under Hellinger misspecification $d_{\mathrm{H}}(p_{m_n}(\tilde{h}, \cdot), p_{m_n}^{\mathrm{true}})
     = O(\varepsilon(m_n))$, the score mean under $p_{m_n}^{\mathrm{true}}$ can have bias of order
     $\varepsilon(m_n)$. Multiplying the empirical score average by $\sqrt{n}$ amplifies this bias
     to $O(\sqrt{n}\,\varepsilon(m_n))$, so centered asymptotic normality requires the joint scaling
     condition $\sqrt{n}\,\varepsilon(m_n) \to 0$ in addition to $\varepsilon(m_n) \to 0$.
- **Machine-checked counterexample**:
  `Papers.arxiv_2206_02986.s3_asymptotic_normality_abs_and_rate_counterexample`
  (`Papers/arxiv_2206_02986/GaussianLocationModel.lean`) proves both:
  1. For every probability space sequence, estimator sequence $\hat{h}_n$, parameter $\tilde{h}$,
     and nonzero variance $v \ne 0$, $\sqrt{n}|\hat{h}_n - \tilde{h}|$ does not converge in
     distribution to $\mathcal{N}(0, v)$.
  2. For $p_j(h, y) = \varphi(y - h)$ and $p_j^{\mathrm{true}}(y) = \varphi(y - (j + 1)^{-1/2})$
     with $m_n = n$, all consistency conditions hold ($\varepsilon_j \to 0$ and
     $\hat{h}_{n,j} \xrightarrow{P} 0$), yet $\sqrt{n}\,\varepsilon(m_n) \not\to 0$ and the signed
     error $\sqrt{n}\,\hat{h}_{n,n}$ fails to converge in distribution to $\mathcal{N}(0, 1)$.
- **Amended formalization**:
  `Papers.arxiv_2206_02986.mleHyperparam_asymptotic_normal` and
  `Papers.arxiv_2206_02986.mleHyperparam_asymptotic_normal_invFisher`
  (`Papers/arxiv_2206_02986/AsymptoticNormality.lean`) prove centered asymptotic normality for the
  signed rescaled error $\sqrt{n K_\infty}(\hat{h}_n - \tilde{h}) \xrightarrow{d} \mathcal{N}(0, 1)$
  and $\sqrt{n}(\hat{h}_n - \tilde{h}) \xrightarrow{d} \mathcal{N}(0, K_\infty^{-1})$ under
  $\sqrt{n}\,\varepsilon(m_n) \to 0$. Joint satisfiability of both consistency and asymptotic
  normality is verified on the Gaussian location model with $m_n = n^2$ in
  `Papers.arxiv_2206_02986.mleHyperparam_gaussian_location_witness`.

---

### 4. Macroscopic vs. Microscopic Observation Variance in the Hierarchical Gaussian Remark (Remark, `arXiv:2206.02986v1`)

- **Source location**:
  `On_a_framework_of_data_assimilation_for_neuronal_networks.tex`, lines 265–278
  (Assumption 1 / Eq. (4)) and lines 569–575 (Remark), in `arXiv:2206.02986v1`.
- **Source discussion**:
  The Remark introduces the averaged Gaussian model $y(t) = \frac{1}{m}\sum_{i=1}^m x_i(t) + \eta(t)$
  with $x_i(t) = \mu_i + \varepsilon_i(t)$, $\mu_i \sim \mathcal{N}(\mu_0, 1)$, and
  $\varepsilon_i(t) \sim \mathcal{N}(0, 1)$ to motivate parameter insensitivity
  (`|p(y | θ, h) - p(y | θ', h)| ≪ 1` as $m \to \infty$) and condition `(R4)`.
- **Note**:
  When macroscopic observation noise $\eta(t)$ is omitted ($\sigma_\eta^2 = 0$), the conditional law
  of $y(t)$ given $\mu = (\mu_1, \dots, \mu_m)$ is $\mathcal{N}(\bar{\mu}, 1/m)$ whereas the
  unconditional marginal law is $\mathcal{N}(\mu_0, 2/m)$ (`remarkObservationMean_hasLaw`). Because
  both variances scale as $1/m$, the variance ratio remains $1 : 2$ for every $m \ge 1$ rather than
  converging to $1$.
- **Machine-checked counterexamples**:
  `Papers.arxiv_2206_02986.remark_ehellingerAffinity_le`,
  `Papers.arxiv_2206_02986.remark_conditional_density_gap_at_mean`, and
  `Papers.arxiv_2206_02986.remark_iid_gaussian_hellinger_counterexample`
  (`Papers/arxiv_2206_02986/Counterexamples.lean`), together with
  `Papers.arxiv_2206_02986.remarkObservationMean_noiseless_hellinger_const`
  (`Papers/arxiv_2206_02986/GaussianLocationModel.lean`), prove that in the $\sigma_\eta^2 = 0$
  regime the Hellinger affinity between $\mathcal{N}(\bar{\mu}, 1/m)$ and $\mathcal{N}(\mu_0, 2/m)$
  is uniformly bounded above by $\sqrt{2\sqrt{2}/3} < 1$ (so Hellinger distance stays strictly
  bounded away from $0$) and that the expected pointwise density gap at $y = \mu_0$ grows as
  $\sqrt{m/(2\pi)}(1 - 2^{-1/2}) \to +\infty$.
- **Amended formalization**:
  `Papers.arxiv_2206_02986.remarkObservationMean_noisy_hellinger_tendsto`
  (`Papers/arxiv_2206_02986/GaussianLocationModel.lean`) shows that when macroscopic observation
  noise has strictly positive variance $\sigma^2 > 0$ — so $y \mid \mu \sim \mathcal{N}(\bar{\mu}_m,
  \sigma^2)$ and $y \sim \mathcal{N}(\mu_0, \sigma^2 + 1/m)$ — convergence $\bar{\mu}_m \to \mu_0$
  implies that the Hellinger affinity converges to $1$ as $m \to \infty$.

---

### 5. Additional Formalization Notes (`arXiv:2206.02986v1`)

- **Hellinger distance normalization (`(R4)`, `S3 Appendix`, `Theorem 2`, `arXiv:2206.02986v1`)**:
  In `On_a_framework_of_data_assimilation_for_neuronal_networks.tex` (line 534), `(R4)` defines the
  Hellinger distance with prefactor $\frac{1}{\sqrt{2}}$, i.e.
  $\bigl(\frac{1}{2}\int (\sqrt{p_1} - \sqrt{p_2})^2\,dy\bigr)^{1/2}$. In
  `Papers/arxiv_2206_02986/HellingerStability.lean`, `densityHellingerDist` reuses Mathlib's
  canonical `InformationTheory.hellingerDist`, which equals
  $\bigl(\int (\sqrt{p_1} - \sqrt{p_2})^2\,dy\bigr)^{1/2} = \sqrt{2}\,d_{\mathrm{Hell}}$.
  Accordingly, `abs_integral_mul_sub_le_hellingerDist` carries the matching $\sqrt{2}$ inside the
  square root ($\sqrt{2\int f^2 p_1 + 2\int f^2 p_2}\,d_{\mathrm{H}}$, equivalent to the paper's
  $2\sqrt{\int f^2 p_1 + \int f^2 p_2}\,d_{\mathrm{Hell}}$), and all asymptotic limits and
  Lipschitz constants in Theorems 1 and 2 are invariant up to this benign $\sqrt{2}$ scaling.
- **Common $m$-indexed density in Eq. (20) (`Theorem 1`, `S3 Appendix`, `arXiv:2206.02986v1`)**:
  In `On_a_framework_of_data_assimilation_for_neuronal_networks.tex` (lines 486–488 and 839), the
  empirical log-likelihood $L(h, Y_1, \dots, Y_n, \Theta_m)$ alternates between a shared
  parameter $\Theta_m$ and $i$-indexed $\Theta_m^i$. Because the proof treats the $n$ score terms
  as identically distributed at fixed $m$, `empiricalNegLogLik`, `mleHyperparam_tendstoInProbability`,
  and `mleHyperparam_asymptotic_normal` formalize the common deterministic $m$-indexed density
  `p m h y` across `i : Fin n` with i.i.d. observations `Y_{n,m,i} ~ pTrue m`.
- **Discrete-time trajectory observation potentials (Theorem 2, S4 Appendix, `arXiv:2206.02986v1`)**:
  In `On_a_framework_of_data_assimilation_for_neuronal_networks.tex` (lines 556–566 and 924–1014),
  Theorem 2 and S4 Appendix formulate the trajectory observation potential as a discrete sum over
  $t \in \{1, \dots, T\}$. In `Papers/arxiv_2206_02986/HellingerStability.lean`,
  `trajectoryObsPotential` and `hellingerDist_trajectoryObsPosterior_le` are formulated over
  finite discrete time indices `Fin T` (with observation trajectories
  `Fin T → EuclideanSpace ℝ (Fin q)` and time-varying measurable observation maps
  `H : Fin T → X → EuclideanSpace ℝ (Fin q)`), and `hellingerDist_stateSeqObsPosterior_le`
  specializes the bound to path spaces `Fin T → E` with a time-homogeneous observation operator
  `Hobs : E → EuclideanSpace ℝ (Fin q)`.
- **Biophysical LIF receptor kinetics and Balloon–Windkessel resting state (LIF and BOLD equations, Table 1, `arXiv:2206.02986v1`)**:
  In `Papers/arxiv_2206_02986/NeuronalHemodynamics.lean`, the four-receptor (AMPA, NMDA,
  $\mathrm{GABA}_A$, $\mathrm{GABA}_B$) leaky integrate-and-fire equations, spike-triggered receptor
  jumps, refractory clamping, and Balloon–Windkessel hemodynamic ODEs are formalized together with
  verified physiological parameter instances from `Table 1` (`table1LifParams`,
  `table1HemodynamicParams`, and `benchmarkFiveNeuronWeights`).

## Source & Attribution

- **Title**: *On a framework of data assimilation for neuronal networks*
- **Author(s)**: Wenyong Zhang, Boyu Chen, Jianfeng Feng, Wenlian Lu
- **Copyright**: Copyright © 2022 Wenyong Zhang, Boyu Chen, Jianfeng Feng, Wenlian Lu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.02986 (`arXiv:2206.02986v1`); arXiv math.DS (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This formalization covers all mathematical definitions, algorithms, lemmas, theorems, and analytical
remarks in `arXiv:2206.02986v1`
(`On_a_framework_of_data_assimilation_for_neuronal_networks.tex`),
stated on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

1. **Bayesian Posterior Well-Posedness in Hellinger Distance** (`HellingerStability.lean`):
   - Hellinger-$L^2$ density expectation difference lemma (S3 Appendix):
     `abs_integral_mul_sub_le_hellingerDist` and `abs_integral_mul_sub_le_two_mul_hellingerDist`.
   - Local Lipschitz stability of trajectory and discrete-time Bayesian posteriors in Hellinger
     distance under quadratic observation potentials (Theorem 2, S4 Appendix):
     `trajectoryObsPosterior`, `isProbabilityMeasure_trajectoryObsPosterior`,
     `hellingerDist_trajectoryObsPosterior_le`, `hellingerDist_stateSeqObsPosterior_le`, and the
     bivariate Gaussian state-space witness `trajectoryObsPosterior_gaussian_witness`.
2. **Asymptotic Consistency of Hierarchical Maximum Likelihood** (`AsymptoticConsistency.lean`):
   - Dominated parametric differentiation under `(R1)`–`(R2)` and first/second-order Bartlett
     identities: `integral_deriv_eq_zero_of_dominated`,
     `integral_secondDeriv_eq_zero_of_dominated`, `integral_score_mul_density_eq_zero`, and
     `integral_secondDeriv_log_mul_density_eq_neg_fisherInfo`.
   - Hellinger misspecification bias bounds, $L^2$ and truncated-$L^1$ weak laws of large numbers
     under Hellinger-convergent pushforward densities, Lagrange Taylor score expansion, and repaired
     consistency in probability for local roots of the empirical score equation (Theorem 1,
     S3 Appendix): `mleHyperparam_tendstoInProbability`.
3. **Asymptotic Normality of Hierarchical Maximum Likelihood** (`AsymptoticNormality.lean`):
   - Convergence of the centered score variance under Hellinger misspecification (`score_variance_tendsto`)
     and repaired Lindeberg–Feller / Slutsky asymptotic normality (Theorem 1, S3 Appendix):
     `mleHyperparam_asymptotic_normal` and `mleHyperparam_asymptotic_normal_invFisher`.
4. **Counterexamples & Gaussian Location Witnesses** (`Counterexamples.lean`, `GaussianLocationModel.lean`):
   - Smooth $1$-periodic three-component Cauchy mixture counterexample to unlocalized global score
     roots (`theorem_1_unlocalized_counterexample`) and discrete-time hierarchical Gaussian
     counterexamples in the $\sigma_\eta^2 = 0$ regime (`remark_iid_gaussian_hellinger_counterexample`,
     `remarkObservationMean_noiseless_hellinger_const`).
   - Repaired macroscopic-noise Hellinger convergence (`remarkObservationMean_noisy_hellinger_tendsto`),
     joint Gaussian location witness instantiating both consistency and asymptotic normality
     (`mleHyperparam_gaussian_location_witness`), and sharpness counterexamples for the $L^2$
     second-log-derivative bound (`s3_secondDeriv_log_not_memLp_two_counterexample`) and the
     $\sqrt{n}\,\varepsilon(m_n) \to 0$ rate condition
     (`s3_asymptotic_normality_abs_and_rate_counterexample`).
5. **Hierarchical Data Assimilation Algorithms & Kernels** (`HierarchicalAssimilation.lean`):
   - Coupled network ODEs and Euler discretization (`CoupledNetworkOde`, `eulerNetworkTrajectory`,
     `exists_coupledLifSubthreshold_solution`), parameter-insensitivity marginal likelihood and
     posterior bounds (`abs_marginalLikelihood_sub_le_of_insensitivity`,
     `abs_posteriorHyperDensity_sub_le_of_insensitivity`), exponential inverse-CDF transport
     (`map_expTransportMap_expMeasure`), Metropolis–Hastings detailed balance and stationarity
     (`mh_detailed_balance`, `mhStepOperator_stationary`), Ensemble Kalman Filter sample covariance,
     Kalman gain, analysis mean update, and quadratic optimality (`ensembleCov_posSemidef`,
     `innovationCov_posDef`, `ensembleMean_enkfAnalysisEnsemble`, `kalmanObjective_strict_minimizer`),
     particle filter Bayes update and Chapman–Kolmogorov identities (`particleFilterUpdate`,
     `chapmanKolmogorov_comp_measure`, `chapmanKolmogorov_density`), and bounded hyperparameter
     sigmoid reparametrization (`hyperparamSigmoid`, `strictMono_hyperparamSigmoid`,
     `hasDerivAt_hyperparamSigmoid_comp_zero`).
6. **Biophysical LIF Neuronal Network & Balloon–Windkessel BOLD Model** (`NeuronalHemodynamics.lean`):
   - Four-synapse (AMPA, NMDA, $\mathrm{GABA}_A$, $\mathrm{GABA}_B$) leaky integrate-and-fire
     subthreshold and spike-jump dynamics (`LifParameters`, `lifSynapticGate`,
     `hasDerivAt_lifSynapticGate_of_not_mem`, `lifSynapticGate_jump_eq`, `lifEulerStep`),
     population spike rate (`populationSpikeRate`), Balloon–Windkessel hemodynamic ODEs and BOLD
     readout (`balloonWindkesselField`, `boldReadout`, `balloonWindkesselField_equilibrium`,
     `hasDerivAt_vasodilatory_lyapunov`, `exists_balloonWindkessel_local_solution`), periodic BOLD
     down-sampling and relative error metrics (`boldDownsample`, `boldRelativeError`), and concrete
     physiological parameter instantiations from `Table 1` (`table1LifParams`,
     `table1HemodynamicParams`, `benchmarkFiveNeuronWeights`).

Empirical simulation plots and numerical benchmark tables (Figures 1–3, Table 2) are numerical
illustrations rather than mathematical theorems; the underlying dynamical equations, assimilation
operators, error metrics, and `Table 1` parameter configurations are formalized directly. Four
mathematical statement discrepancies in `arXiv:2206.02986v1` (local root identifiability in
Theorem 1, second log-derivative $L^2$ integrability and $\sqrt{n}\,\varepsilon(m_n) \to 0$ scaling
in S3 Appendix, and macroscopic vs. microscopic observation noise in the Remark) are documented with
compiling counterexamples and amended theorems in `## Formalization Notes`.

## Module Layout

| File | Description |
|:--- |:--- |
| `Papers/arxiv_2206_02986/HellingerStability.lean` | Hellinger-$L^2$ expectation bounds, Theorem 2 trajectory/sequence posterior Lipschitz stability, and bivariate Gaussian witness |
| `Papers/arxiv_2206_02986/AsymptoticConsistency.lean` | Dominated Leibniz differentiation, Bartlett identities, Hellinger bias transfer, WLLN, Taylor score remainder, and local MLE consistency |
| `Papers/arxiv_2206_02986/AsymptoticNormality.lean` | Centered score variance convergence and Lindeberg–Feller / Slutsky MLE asymptotic normality |
| `Papers/arxiv_2206_02986/Counterexamples.lean` | Periodic Cauchy mixture counterexample to unlocalized MLE consistency and hierarchical Gaussian Remark counterexamples |
| `Papers/arxiv_2206_02986/GaussianLocationModel.lean` | Hierarchical Gaussian observation laws, joint consistency/normality witness, and `S3 Appendix` sharpness counterexamples |
| `Papers/arxiv_2206_02986/HierarchicalAssimilation.lean` | Coupled network ODEs, parameter insensitivity, exponential inverse-CDF transport, MCMC, EnKF optimality, particle filter, and sigmoid transform |
| `Papers/arxiv_2206_02986/NeuronalHemodynamics.lean` | Four-receptor LIF network dynamics, Balloon–Windkessel hemodynamic BOLD ODEs, and `Table 1` physiological witnesses |

## Canonical Upstream Carriers Reused

- **Information theory & Bayesian posteriors**: `InformationTheory.hellingerDist`,
  `InformationTheory.hellingerAffinity`, `InformationTheory.ehellingerAffinity`,
  `InformationTheory.hellingerIntegral_gaussianReal_of_pos`, `ProbabilityTheory.gibbsPosterior`,
  `ProbabilityTheory.hellingerDist_gibbsPosterior_le_gibbsDataStabilityConst`.
- **Probability & weak convergence**: `ProbabilityTheory.gaussianReal`,
  `ProbabilityTheory.gaussianPDFReal`, `ProbabilityTheory.expMeasure`, `ProbabilityTheory.cdf`,
  `ProbabilityTheory.Kernel`, `MeasureTheory.TendstoInDistribution`,
  `ProbabilityTheory.tendstoInDistribution_sum_of_lyapunov`,
  `TauCeti.Probability.integral_sq_gaussianReal`,
  `TauCeti.Probability.integral_sub_pow_four_gaussianReal`.
- **Analysis, ODEs & linear algebra**: `hasDerivAt_integral_of_dominated_loc_of_deriv_le`,
  `IsPicardLindelof`, `EuclideanSpace ℝ (Fin d)`, `Matrix.PosDef`, `Matrix.PosSemidef`.
