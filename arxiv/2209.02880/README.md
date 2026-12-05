# Data Forecasts of the Epidemic COVID-19 by Deterministic and Stochastic Time-Dependent Models (`arXiv:2209.02880v1`)

This formalization covers all mathematical definitions, differential-equation and difference-equation models, algebraic rate-recovery identities, ridge-regression normal equations, discrete-time Markov chain transitions, final-size and maximum-size recurrences, Algorithms 1–4, branching-process extinction probabilities, and the Section 5.4 USA parameter regime verification from `arXiv:2209.02880v1`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). For the unamended total-population invariance statement of Theorem 2.1 (Section 2), we commit an explicit standard-Lean-axioms counterexample when $\rho > 0$ (`Papers.arxiv_2209_02880.thm2_1_not_invariantSet`) alongside the repaired living-population invariance theorem (`Papers.arxiv_2209_02880.saivrd_positively_invariant`) and the $\rho = 0$ invariance theorem (`Papers.arxiv_2209_02880.saivrd_positively_invariant_of_rho_zero`). Empirical data-fitting plots and numerical simulation figures in Sections 5.1–5.3 (which depend on external COVID-19 surveillance datasets) are not formalized as theorems.

## Source & Attribution

- **Title**: *Data Forecasts of the Epidemic COVID-19 by Deterministic and Stochastic Time-Dependent Models*
- **Author(s)**: Bo-Sheng Chen, Zong-Ying Wu, Yen-Jia Chen, Jann-Long Chern
- **Copyright**: Copyright © 2022 Bo-Sheng Chen, Zong-Ying Wu, Yen-Jia Chen, Jann-Long Chern (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.02880 (`arXiv:2209.02880v1`); arXiv q-bio.PE (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

The following mathematical discrepancies appear in the source paper (`arXiv:2209.02880v1`) and are documented alongside compiling standard-Lean-axioms counterexamples and repaired formulations:

1. **Section 2, Theorem 2.1 — Total population derivative and upper bound**:
   - **Source statement**: The proof of Theorem 2.1 sums the six ODEs in Eq. (1) to write $\frac{dN(t)}{dt} = B - \mu N(t)$ and concludes that $N(t) = S(t) + A(t) + I(t) + V(t) + R(t) + D(t) \le \frac{B}{\mu} + N_0$.
   - **Discrepancy**: In Eq. (1), the deceased compartment satisfies $D'(t) = \rho I(t)$ with no $-\mu D(t)$ removal term, so summing the six equations yields $N'(t) = B - \mu(S + A + I + V + R) = B - \mu(N - D)$. Whenever $\rho > 0$ and $I(t) > 0$, $D(t)$ accumulates monotonically and $N(t)$ can exceed $B/\mu + N_0$, whereas the living population $L(t) = S(t) + A(t) + I(t) + V(t) + R(t)$ satisfies $L'(t) = B - \mu L(t) - \rho I(t) \le B - \mu L(t)$ and remains bounded in $[0, B/\mu + N_0]$.
   - **Formalization**: `Papers.arxiv_2209_02880.saivrd_hasDerivAt_total`, `Papers.arxiv_2209_02880.saivrd_hasDerivAt_living`, `Papers.arxiv_2209_02880.saivrd_living_population_le`, `Papers.arxiv_2209_02880.saivrd_positively_invariant`, and `Papers.arxiv_2209_02880.saivrd_positively_invariant_of_rho_zero` in `Papers/arxiv-2209.02880/DeterministicModel.lean`, with counterexamples `Papers.arxiv_2209_02880.erratum_total_population_deriv_counterexample`, `Papers.arxiv_2209_02880.erratum_thm2_1_invariantSet_counterexample`, and `Papers.arxiv_2209_02880.thm2_1_not_invariantSet`.

2. **Section 2, Eq. (2) — Sign of the linear term in the characteristic polynomial**:
   - **Source statement**: Eq. (2) writes the quadratic factor of $\det(\lambda I - J(E^*))$ as
     $$\lambda^2 - \left(v + w + 2\mu + \frac{\beta}{N_0}(A^* - S^*)\right)\lambda + \left((v + \mu)\left(w + \mu - \frac{\beta}{N_0}S^*\right) + \frac{\beta}{N_0}A^*(w + \mu)\right).$$
   - **Discrepancy**: Expanding $(\lambda + v + \mu + (\beta/N_0)A^*)(\lambda + w + \mu - (\beta/N_0)S^*) + (\beta/N_0)^2 A^* S^*$ gives the opposite sign $+ (v + w + 2\mu + (\beta/N_0)(A^* - S^*))\lambda$ on the linear coefficient (as required by the Routh–Hurwitz stability condition in Theorems 2.2 and 2.3).
   - **Formalization**: `Papers.arxiv_2209_02880.saivrdReducedJacobian_charpoly` in `Papers/arxiv-2209.02880/DeterministicStability.lean`, with counterexample `Papers.arxiv_2209_02880.erratum_charpoly_sign_counterexample`.

3. **Section 2, Theorem 2.3 proof — Algebraic factor in $I^*$ at the endemic equilibrium**:
   - **Source statement**: The proof of Theorem 2.3 writes $I^* = \frac{1}{1 + 1/w}\frac{B - (v+\mu)(w+\mu)N_0/\beta}{(w+\mu)(\rho+\gamma+\mu)}$.
   - **Discrepancy**: Substituting $A^* = \frac{B - (v+\mu)(w+\mu)N_0/\beta}{w+\mu}$ into the equilibrium relation $0 = w A^* - (\rho + \gamma + \mu) I^*$ gives $I^* = \frac{w}{w+\mu}\frac{B - (v+\mu)(w+\mu)N_0/\beta}{\rho+\gamma+\mu}$, which has numerator factor $w$ rather than $\frac{1}{1+1/w} = \frac{w}{w+1}$ whenever $w \notin \{0, 1\}$.
   - **Formalization**: `Papers.arxiv_2209_02880.endemicPoint`, `Papers.arxiv_2209_02880.endemicEquilibrium_iff`, and `Papers.arxiv_2209_02880.endemicEquilibrium_isLocallyAsymptoticallyStable` in `Papers/arxiv-2209.02880/DeterministicStability.lean`, with counterexample `Papers.arxiv_2209_02880.erratum_endemic_I_star_counterexample`.

4. **Section 4.1 — Extraneous factor $j$ in the time-independent SARV transition probabilities**:
   - **Source statement**: The two display transition formulas at the start of Section 4.1 write $\frac{\lambda s(1 - j\theta)}{\lambda s(1 - j\theta) + N\alpha}$ and $\frac{N\alpha}{\lambda s(1 - j\theta) + N\alpha}$.
   - **Discrepancy**: In the time-independent SARV chain, the vaccination parameter $\theta$ is constant across steps $j$, so the factor is $(1 - \theta)$ (as written immediately below in Eqs. (9) and (10)).
   - **Formalization**: `Papers.arxiv_2209_02880.sarvInfProb`, `Papers.arxiv_2209_02880.sarvRecProb`, and `Papers.arxiv_2209_02880.sarvTransitionKernel` in `Papers/arxiv-2209.02880/StochasticSARV.lean`, with counterexample `Papers.arxiv_2209_02880.erratum_sarv_timeIndep_j_factor_counterexample`.

5. **Section 4.1, Eq. (10) — Diagonal boundary case $m = a$ in the maximum size distribution**:
   - **Source statement**: Eq. (10) states $Q_0(0, s) = 1$, $Q_m(0, s) = 0$ for $m > 0$, $Q_m(a, s) = 0$ for $m < a$ or $a + s < m$, and applies the recurrence $Q_m(a, s) = p_{\mathrm{inf}}(s) Q_m(a+1, s-1) + p_{\mathrm{rec}}(s) Q_m(a-1, s)$ in all remaining cases (`"otherwise"`).
   - **Discrepancy**: Applying the recurrence when $m = a \ge 1$ and $s \ge 1$ uses $Q_1(0, s) = 0$, which forces $Q_1(1, s) = 0$ (and hence $\sum_{m=a}^{a+s} Q_m(a, s) < 1$ whenever $1 \le a \le s$ and $\alpha > 0$) because $Q_m(a, s)$ does not track the running peak already attained at state $(a, s)$. Algorithm 4 uses the repaired diagonal normalization $Q_a(a, s) = 1 - \sum_{m=a+1}^{a+s} Q_m(a, s)$ and applies the recurrence for $m > a$.
   - **Formalization**: `Papers.arxiv_2209_02880.maxSizeProb`, `Papers.arxiv_2209_02880.sum_maxSizeProb_eq_one`, `Papers.arxiv_2209_02880.maxSizeProb_diag_eq_one_sub_sum`, and `Papers.arxiv_2209_02880.maxSizeProb_eq_markovChainLaw_sup` in `Papers/arxiv-2209.02880/StochasticSARV.lean`, with counterexample `Papers.arxiv_2209_02880.erratum_maxSizeProb_literal_deficiency`.

## Module Structure

- `Papers/arxiv-2209.02880.lean` — Top-level umbrella re-exporting all six submodules.
- `Papers/arxiv-2209.02880/DeterministicModel.lean` — **Section 2**:
  - Six-compartment deterministic SAIVRD ODE system (Eq. (1)), global forward existence and uniqueness: `IsSAIVRDSolution`, `saivrd_hasDerivAt_total`, `saivrd_hasDerivAt_living`, `saivrd_living_population_le`, `exists_saivrdSolution`, `saivrdSolution_eqOn`.
  - Positive invariance of the living-population region and strict positivity (Theorem 2.1): `saivrd_positively_invariant`, `saivrd_A_lower_bound`, `saivrd_positively_invariant_of_rho_zero`, `thm2_1_not_invariantSet`, `erratum_thm2_1_invariantSet_counterexample`.
- `Papers/arxiv-2209.02880/DeterministicStability.lean` — **Section 2**:
  - Basic reproduction number (Eq. (3)) and reduced five-dimensional Jacobian characteristic polynomial (Eq. (2)): `saivrdR0`, `saivrdReducedField`, `saivrdReducedFieldVec`, `saivrdReducedJacobian`, `saivrdReducedJacobian_charpoly`.
  - Local asymptotic stability of the disease-free equilibrium (Theorem 2.2) and endemic equilibrium (Theorem 2.3): `dfePoint`, `dfePointVec`, `dfe_isEquilibrium`, `dfe_spectral_stability_iff`, `dfe_isLocallyAsymptoticallyStable_iff`, `endemicPoint`, `endemicPointVec`, `endemicEquilibrium_iff`, `endemicEquilibrium_isLocallyAsymptoticallyStable`.
- `Papers/arxiv-2209.02880/TimeVaryingForecast.lean` — **Section 3**:
  - Daily discrete-time SAIVRD step (Eq. (4)) and inverse rate recovery (Eq. (5)): `discreteSAIVRDStep`, `recoverRates`, `recoverRates_left_inv`, `discreteSAIVRDStep_right_inv`.
  - FIR predictor (Eq. (6)), $\ell^2$-regularized ridge objective (Eq. (7)), positive definiteness of $\alpha I + A$, and unique global minimizer $(\alpha I + A)^{-1}\mathbf{b}$: `firEval`, `ridgeObjective`, `ridgeMatrix_posDef_of_pos`, `normalGradient_unique_minimizer`.
  - Data preprocessing and Algorithms 1–3: `preprocessCompartments`, `bestOrderSearcher`, `bestOrderSearcher_minimizes_err`, `shortTermPredict`, `shortTermPredict_beta_nonneg`, `multiDayPredict`, `multiDayPredict_eq_of_le`, `multiDayPredict_beta_nonneg`.
- `Papers/arxiv-2209.02880/StochasticSARV.lean` — **Section 4.1**:
  - Discrete-time Markov SARV kernel on `TauCeti.Probability.markovChainLaw`: `SARVState`, `sarvInfProb`, `sarvRecProb`, `sarvTransitionKernel`, `isMarkovKernel_sarvTransitionKernel`.
  - Final size distribution $P_m(a, s)$ (Eqs. (8) and (9)) and absorption/hitting-time identities: `finalSizeProb`, `finalSizeProb_mem_Icc`, `sum_finalSizeProb_eq_one`, `finalSizeProb_eq_markovChainLaw_absorption`, `finalSizeProb_eq_markovChainLaw_hittingTime`.
  - Maximum simultaneous infection distribution $Q_m(a, s)$ (Eq. (10)) and diagonal normalization: `maxSizeProb`, `maxSizeProb_mem_Icc`, `sum_maxSizeProb_eq_one`, `maxSizeProb_diag_eq_one_sub_sum`, `maxSizeProb_eq_markovChainLaw_sup`, `maxSizeProb_eq_markovChainLaw_hittingTime`.
- `Papers/arxiv-2209.02880/TimeDependentSARV.lean` — **Section 4.2**:
  - Step-count path invariant $j = 2(N - 1 - s) - (a - 1)$, daily-to-step parameter scaling (Eqs. (11) and (12)), time-varying recurrences (Eqs. (13) and (14)), coupling to `ProbabilityTheory.inhomMarkovChainLaw`, and Algorithm 4: `sarvStepIndex`, `IsValidSARVPath`, `sarvStepIndex_of_validPath`, `timeDepSarvRates`, `timeDepSarvKernel`, `timeDepFinalSizeProb`, `timeDepFinalSizeProb_init_eq_inhomMarkovChainLaw`, `timeDepMaxSizeProb`, `timeDepMaxSizeProb_init_eq_inhomMarkovChainLaw`, `algFinalAndMaxSize`.
- `Papers/arxiv-2209.02880/ExtinctionProb.lean` — **Section 4.3 & Section 5.4**:
  - Large-population force-of-infection limit, offspring probability generating function $G(u) = \alpha / (\alpha + \lambda(1-\theta)(1-u))$, and Galton–Watson extinction probability $u^* = \min(1, 1/R_0^{\mathrm{SARV}})$ via `ProbabilityTheory.gwExtinctionProb`: `sarvR0`, `tendsto_sarvForceOfInfection_atTop`, `sarvOffspringPGF`, `integral_exp_offspringPGF`, `isLeast_sarvOffspringPGF_fixedPoint`, `sarvExtinctionProb_eq_gwExtinctionProb`.
  - Radial limit $\lim_{z \to 1^-} \Omega_\infty(z) = 1 - \omega_\infty$ (`Real.tendsto_tsum_powerSeries_nhdsWithin_lt`) and USA parameter regime bounds: `sarvOmegaInfty`, `tendsto_sarvOmegaInfty_nhdsWithin_lt`, `usa_sarv_extinction_bounds`.
