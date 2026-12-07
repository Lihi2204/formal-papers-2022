# Null Recurrence and Transience for a Binomial Catastrophe Model in Random Environment

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

- **Authors**: Luiz Renato Fontes, Fabio P. Machado, Rinaldo B. Schinazi
- **Title**: *Null recurrence and transience for a binomial catastrophe model in random environment*
- **arXiv Version**: `arXiv:2211.14193v2` (https://arxiv.org/abs/2211.14193)

## Scope

Every mathematical definition, lemma, theorem, example, and coupling construction in the compiled
source (`main.tex`) is formalized inside
`namespace Papers.arxiv_2211_14193` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with **Theorem 2** (`thm2_isTransient`) valid for all `ℕ`-valued influx laws
(including `P(Z = 0) > 0`) and **Section 5** (`main.tex:144-151`, `584-615`) proved across the full
Markov-chain coupling and transfer pipeline (`NeutsKernel.lean`, `NeutsCompoundLaw.lean`,
`NeutsProcessLaw.lean`, `NeutsEmbeddedTransfer.lean`, and `NeutsTransfer.lean`). Figure 1
(`Neuts2022fig.pdf`, `main.tex:111, 666-669`) is an empirical Monte
Carlo simulation plot rather than a mathematical theorem or definition.

## Mathematical Overview and Section-to-Module Mapping

The model is a discrete-time Markov chain $(X_n)_{n \ge 0}$ on $\mathbb{N}$ driven by an i.i.d.
sequence of environment-influx pairs $(\beta_n, Z_n)_{n \ge 1}$ with law $\nu$ on $(0, 1) \times \mathbb{N}$:
given $X_n = x$ and $(\beta_{n+1}, Z_{n+1}) = (\beta, z)$, the number of survivors $B_n$ is
distributed as $\mathrm{Bin}(x, \beta)$ and $X_{n+1} = B_n + z$. Letting
$$\mu = -E[\ln \beta_1] \in (0, \infty),$$
the paper classifies recurrence, transience, positive recurrence, and null recurrence in terms of
the logarithmic tail $t \mapsto t P(\ln Z_1 > t)$ and the logarithmic moment $E[\ln Z_1]$.

| Paper Section | Module | Key Declarations |
| :--- | :--- | :--- |
| **Section 1**: Model, transition kernel, Hypotheses 1–2, irreducibility (`main.tex:51-112`) | `Papers/arxiv_2211_14193/Defs.lean` | `catastropheStepMeasure`, `catastropheKernel`, `populationX`, `survivorsB`, `survivalProd`, `forwardSurvivalProd`, `meanLogSurvival`, `returnExponent`, `returnIntegral`, `HasFiniteLogEnvironmentMoment`, `Hypothesis1`, `Hypothesis2`, `HasFiniteLogInfluxMoment`, `communicates_catastropheKernel_of_ge`, `isRecurrent_catastropheKernel_iff_base`, `isTransient_catastropheKernel_iff_base`, `isPositiveRecurrent_catastropheKernel_iff_base`, `isNullRecurrent_catastropheKernel_iff_base` |
| **Section 4.1 (Part 1)**: Distributional representation (**Lemma 4**, `main.tex:165-204`) | `Papers/arxiv_2211_14193/Representation.lean` | `condRepMeasure`, `condRepMeasureFrom`, `catastropheKernel_pow_eq_bind`, `catastropheKernel_pow_zero_eq_bind`, `hasLaw_populationX_catastropheKernel_pow_zero`, `hasLaw_populationX_bind_condRepMeasure`, `pgf_catastropheKernel_pow_zero_eq_integral_exp` |
| **Section 4.1 (Part 2)**: Time reversal, **Equation (4)**, and recurrence bridge (`main.tex:205-239`) | `Papers/arxiv_2211_14193/ReturnBridge.lean` | `pgf_catastropheKernel_pow_zero_eq_integral_exp_one_i`, `identDistrib_sum_log_survivalProd_returnExponent`, `catastropheKernel_pow_zero_real_singleton_eq_mul_returnIntegral`, `catastropheKernel_pow_zero_real_one_eq_mul_returnIntegral`, `isTransient_catastropheKernel_of_ge_of_summable_returnIntegral`, `isRecurrent_catastropheKernel_of_not_summable_returnIntegral` |
| **Section 4.1 (Part 3)**: **Lemma 5**, **Lemma 6**, Harris-FKG bound, and **Theorem 1** (`main.tex:83-90`, `240-397`) | `Papers/arxiv_2211_14193/Recurrence.lean` | `laplace_transform_nat_eq_one_sub_tsum`, `lemma3_series_tail_le`, `limsup_full_series_le`, `exists_lowerTail_meanLogSurvival_bound`, `harris_setIntegral_ge_mul_measureReal_of_antitone`, `returnIntegral_ge_setIntegral_mul_tail`, `thm1_not_summable_returnIntegral`, `thm1_isRecurrent` |
| **Section 4.2**: Cramér-Chernoff bound, Laplace tail asymptotic, and **Theorem 2** (`main.tex:96-102`, `399-487`; allows `P(Z = 0) > 0`) | `Papers/arxiv_2211_14193/Transience.lean` | `exists_upperTail_meanLogSurvival_bound`, `summable_prob_compl_eventB`, `seqU_eq_exp_neg_seqVSum`, `returnIntegral_le_seqU_add_prob_compl_eventB`, `tendsto_integral_log_ratio_exp`, `eventually_seqVTerm_ge`, `summable_seqU`, `thm2_summable_returnIntegral`, `thm2_isTransient` |
| **Section 4.3**: **Lemma 7**, stationary law, PGF decay, and **Theorem 3** (`main.tex:106-109`, `489-583`) | `Papers/arxiv_2211_14193/PositiveRecurrence.lean` | `lem_logmoment_iff`, `stationaryCatastropheMeasure`, `isProbabilityMeasure_stationaryCatastropheMeasure`, `invariant_stationaryCatastropheMeasure`, `tendsto_exp_sum_log_forwardSurvivalProd_zero`, `thm3_isPositiveRecurrent_iff`, `thm3_isPositiveRecurrent_one_iff`, `isNullRecurrent_catastropheKernel_iff` |
| **Sections 3 & 5**: Neuts' model coupling & compound geometric influx (`main.tex:140-155`, `584-616`) | `Papers/arxiv_2211_14193/NeutsModel.lean` | `neutsRenewalTime`, `neutsProcessY`, `neutsEmbeddedX`, `neutsCompoundZ`, `neutsEmbeddedX_succ`, `integrable_log_compoundSum_iff`, `tendsto_sum_Icc_logTail_of_tendsto`, `tendsto_compoundSum_logTail_of_tendsto`, `tendsto_compoundSum_logTail_zero`, `tendsto_compoundSum_logTail_atTop`, `exists_compoundSum_probSpace_of_measure` (using `ProbabilityTheory.geometricMeasure`) |
| **Section 5 (Part 1)**: Compound geometric law, Neuts Markov kernel `neutsKernel`, irreducibility & stationarity (`main.tex:144-151`, `586-615`) | `Papers/arxiv_2211_14193/NeutsKernel.lean` | `compoundRandomSum_geometricMeasure_singleton_zero`, `compoundRandomSum_geometricMeasure_singleton_ge_succ`, `pgf_compoundRandomSum_geometricMeasure`, `hasLaw_compoundSum_eq_compoundRandomSumMeasure`, `neutsStepMeasure`, `neutsKernel`, `communicates_neutsKernel`, `communicates_catastropheKernel_compoundRandomSum_geometricMeasure`, `pgf_neutsKernel_comp`, `pgf_catastropheKernel_comp_prod`, `invariant_neutsKernel_pCat_iff_catastropheKernel`, `invariant_neutsKernel_iff_catastropheKernel` |
| **Section 5 (Part 2)**: I.i.d. distribution of `neutsCompoundZ` (`main.tex:612`) | `Papers/arxiv_2211_14193/NeutsCompoundLaw.lean` | `berSeqLaw` (on `TauCeti.Probability.uniformMeasure 0 1`), `berSeqLaw_map_sum_range`, `hasLaw_berSeq_sum`, `measure_renewalPattern`, `measure_geom_and_blockSum`, `hasLaw_neutsCompoundZ`, `iIndepFun_neutsCompoundZ` |
| **Section 5 (Part 3)**: Markov chain laws of `(Y_n)` & `(X'_n)`, Green's-series identity, recurrence/transience at `0` (`main.tex:586-615`) | `Papers/arxiv_2211_14193/NeutsProcessLaw.lean` | `measurable_neutsProcessY`, `measurable_neutsEmbeddedX`, `hasLaw_neutsProcessY`, `hasLaw_neutsEmbeddedX_of_init_zero`, `exists_neutsProcess_probSpace`, `tsum_pow_neutsKernel_zero_eq`, `isRecurrent_neutsKernel_iff_catastropheKernel`, `isTransient_neutsKernel_iff_catastropheKernel` |
| **Section 5 (Part 4)**: Theorems 1–3 for embedded chain `(X'_n)` (`main.tex:144-151`, `612-615`) | `Papers/arxiv_2211_14193/NeutsEmbeddedTransfer.lean` | `integrable_log_compoundGeomMeasure_iff`, `limsup_logTail_compoundGeomMeasure_lt_of_scaled`, `tendsto_logTail_compoundGeomMeasure_zero`, `lt_liminf_logTail_compoundGeomMeasure_of_scaled`, `tendsto_logTail_compoundGeomMeasure_atTop`, `thm1_embeddedX_isRecurrent_of_compoundTail`, `thm1_embeddedX_isRecurrent_of_scaled`, `thm2_embeddedX_isTransient_of_compoundTail`, `thm2_embeddedX_isTransient_of_scaled`, `thm3_embeddedX_isPositiveRecurrent_iff`, `embeddedX_isNullRecurrent_iff` |
| **Section 5 (Part 5)**: Theorems 1–3 for `(Y_n)`, joint coupling & Markov-chain separation (`main.tex:144-151`, `588-615`) | `Papers/arxiv_2211_14193/NeutsTransfer.lean` | `isPositiveRecurrent_neutsKernel_iff_catastropheKernel`, `isNullRecurrent_neutsKernel_iff_catastropheKernel`, `isRecurrent_neutsKernel_iff_catastropheKernel_state`, `isTransient_neutsKernel_iff_catastropheKernel_state`, `isPositiveRecurrent_neutsKernel_iff_catastropheKernel_state`, `isNullRecurrent_neutsKernel_iff_catastropheKernel_state`, `thm1_neutsKernel_isRecurrent_of_scaled`, `thm2_neutsKernel_isTransient_of_scaled`, `thm3_neutsKernel_isPositiveRecurrent_iff`, `neutsKernel_isNullRecurrent_iff`, `thm1_neutsKernel_pCat_isRecurrent`, `thm2_neutsKernel_pCat_isTransient`, `thm3_neutsKernel_pCat_isPositiveRecurrent_iff`, `hasLaw_neutsProcessY_and_embeddedX_of_init_zero`, `exists_beta_separating_neuts_and_catastrophe` |
| **Section 2**: Log-Pareto phase transition example on `catastropheKernel` (`main.tex:113-139`) | `Papers/arxiv_2211_14193/ExamplesAndNeuts.lean` | `logParetoMeasure`, `logParetoEnvMeasure`, `tendsto_logPareto_tail_ratio`, `tendsto_logPareto_tail_one`, `criticalBeta`, `isPositiveRecurrent_catastropheKernel_logPareto_of_one_lt`, `isTransient_catastropheKernel_logPareto_of_lt_one`, `not_isPositiveRecurrent_catastropheKernel_logPareto_one`, `isNullRecurrent_catastropheKernel_logPareto_one_of_lt_criticalBeta`, `isTransient_catastropheKernel_logPareto_one_of_criticalBeta_lt`, `exists_beta_gt_criticalBeta_isTransient_catastropheKernel_logPareto_one`, `exists_compoundSum_logPareto_one_probSpace` |

## Source & Attribution

- **Title**: *Null recurrence and transience for a binomial catastrophe model in random environment*
- **Authors**: Luiz Renato Fontes, Fabio P. Machado, Rinaldo B. Schinazi
- **Source**: `arXiv:2211.14193v2`, https://arxiv.org/abs/2211.14193
- **Copyright**: Copyright (c) 2022 the author(s)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/; full legal code at https://creativecommons.org/licenses/by/4.0/legalcode). Provided without warranties as stated in Section 5 of the CC BY 4.0 license.
- **Modifications**: This directory and `Papers/arxiv_2211_14193.lean` contain an AI-generated Lean 4 adaptation and formalization of the mathematical definitions, lemmas, theorems, examples, and proofs from `main.tex`. No endorsement by the original authors is implied.

## Formalization Notes

This document records two minor typographical and scaling discrepancies identified in the compiled source of:

- **Authors**: Luiz Renato Fontes, Fabio P. Machado, Rinaldo B. Schinazi
- **Title**: *Null recurrence and transience for a binomial catastrophe model in random environment*
- **Source Version**: `arXiv:2211.14193v2` (`main.tex`)

---

### 1. Section 2 (`main.tex:122-123` vs. `main.tex:136-138`): Inequality Direction in the `a = 1` Summary Bullet

- **Compiled Source Location**: Section 2 (*An example*), third bullet point (`main.tex:122-123`), compared against the proof paragraph on the same page (`main.tex:136-138`), in `arXiv:2211.14193v2`.
- **Source Statement**:
  - In the summary list (`main.tex:122-123`): *"If $a=1$ then there exists a critical value $\beta_c\in (0,1)$ such that if $\beta<\beta_c$ then $(X_n)$ is transient while if $\beta>\beta_c$ the chain is null recurrent."*
  - In the proof three sentences later (`main.tex:136-138`): *"Let $\beta_c=\exp(-C)$. Since $\beta$ is deterministic $\mu=-\ln \beta$. By Theorem 1, if $\beta<\beta_c$ the chain is recurrent and therefore null recurrent. On the other hand if $\beta>\beta_c$ by Theorem 2 the chain is transient."*
- **Mathematical Explanation**:
  At $a = 1$, the influx distribution $P(Z = k) = C / (k (\ln k)^2)$ ($k \ge 2$) satisfies $\lim_{t \to \infty} t P(\ln Z > t) = C > 0$ (`tendsto_logPareto_tail_one`). For a deterministic survival probability $\beta \in (0, 1)$, the logarithmic survival drift is $\mu = -\ln \beta$. Since $x \mapsto -\ln x$ is strictly decreasing on $(0, \infty)$ and $\beta_c = \exp(-C)$ (`criticalBeta`), the Theorem 1 recurrence threshold $\limsup_{t \to \infty} t P(\ln Z > t) = C < \mu = -\ln \beta$ holds if and only if $\beta < \beta_c$, whereas the Theorem 2 transience threshold $\liminf_{t \to \infty} t P(\ln Z > t) = C > \mu = -\ln \beta$ holds if and only if $\beta > \beta_c$. The proof at `main.tex:136-138` states the directions accurately; the summary bullet at `main.tex:123` has the inequality signs `<` and `>` transposed.
- **Lean Counterexample & Repaired Statements** (`Papers/arxiv_2211_14193/ExamplesAndNeuts.lean`):
  - **Genuine-carrier Markov chain counterexample** to the summary bullet (`main.tex:123`):
    `Papers.arxiv_2211_14193.exists_beta_gt_criticalBeta_isTransient_catastropheKernel_logPareto_one` constructs $\beta = (\beta_c + 1)/2 \in (\beta_c, 1)$ and proves that on the actual Section 2 Markov chain `catastropheKernel (logParetoEnvMeasure β 1)` (where `logParetoEnvMeasure β 1 = (Measure.dirac β).prod (logParetoMeasure 1)`), every state $x \ge 2$ satisfies `IsTransient x` and `¬ IsNullRecurrent x`.
  - **Sharp repaired Markov chain theorems** matching the proof (`main.tex:136-138`):
    - `Papers.arxiv_2211_14193.isNullRecurrent_catastropheKernel_logPareto_one_of_lt_criticalBeta`: for all $\beta \in (0, \beta_c)$ and $x \ge 2$, `(catastropheKernel (logParetoEnvMeasure β 1)).IsNullRecurrent x`.
    - `Papers.arxiv_2211_14193.isTransient_catastropheKernel_logPareto_one_of_criticalBeta_lt` and `not_isNullRecurrent_catastropheKernel_logPareto_one_of_criticalBeta_lt`: for all $\beta \in (\beta_c, 1)$ and $x \ge 2$, `(catastropheKernel (logParetoEnvMeasure β 1)).IsTransient x` and `¬ (catastropheKernel (logParetoEnvMeasure β 1)).IsNullRecurrent x`.
    - Threshold equivalences `lt_criticalBeta_iff` ($\beta < \beta_c \leftrightarrow C < -\ln \beta$) and `criticalBeta_lt_iff` ($\beta_c < \beta \leftrightarrow -\ln \beta < C$).

---

### 2. Section 5 (`main.tex:612-615`): Mean-Cluster-Size Factor $E[G'] = p / (1 - p)$ in the Finite-Limit Tail Comparison for Neuts' Compound Influx

- **Compiled Source Location**: Section 5 (*Neuts' model*), concluding paragraph (`main.tex:612-615`), in `arXiv:2211.14193v2`.
- **Source Statement**:
  *"Note that $(Z_n')$ is an i.i.d. sequence for which $Z'$ has the same distribution as $\sum_{i=1}^{G'} Z_i$, where $P(G' \ge k) = p^k$ for $k \ge 0$. Observe now that the conditions on the distribution of $Z$ in Theorems 1, 2 and 3 are equivalent to the conditions on the distribution of $Z'$."*
- **Mathematical Explanation**:
  For Theorem 3 (`main.tex:106-109`, `main.tex:150`), the logarithmic moment condition $E[\ln Z] < \infty$ is indeed equivalent to $E[\ln^+ Z'] < \infty$ for all $p \in (0, 1)$, and the zero/infinite tail-limit cases $\lim_{t \to \infty} t P(\ln Z > t) = 0$ and $\lim_{t \to \infty} t P(\ln Z > t) = \infty$ are likewise invariant under compounding by $G'$. However, in the boundary regime where $\lim_{t \to \infty} t P(\ln Z > t) = c \in (0, \infty)$ is finite and nonzero (as in the critical $a = 1$ log-Pareto law of Section 2), each $m$-fold sum $S_m = \sum_{i=1}^m Z_i$ satisfies $\lim_{t \to \infty} t P(\ln S_m > t) = m c$ because $\max_{1 \le i \le m} Z_i \le S_m \le m \max_{1 \le i \le m} Z_i$ (`tendsto_sum_Icc_logTail_of_tendsto`). Averaging against the geometric weights $P(G' = m) = (1 - p) p^m$ ($m \ge 0$) scales the asymptotic tail constant by the mean number of summands $E[G'] = \sum_{m=0}^\infty m (1 - p) p^m = p / (1 - p)$:
  $$\lim_{t \to \infty} t P(\ln Z' > t) = \frac{p}{1 - p} \lim_{t \to \infty} t P(\ln Z > t).$$
  Consequently, when $p \ne 1/2$ (so $E[G'] = p / (1 - p) \ne 1$), comparing the compound tail limit against $\mu$ corresponds to comparing the single-step tail limit $\lim_{t \to \infty} t P(\ln Z > t)$ against $\frac{1 - p}{p} \mu$ rather than $\mu$.
- **Lean Counterexample & Repaired Statements** (`Papers/arxiv_2211_14193/NeutsModel.lean`, `Papers/arxiv_2211_14193/ExamplesAndNeuts.lean`, `Papers/arxiv_2211_14193/NeutsKernel.lean`, `Papers/arxiv_2211_14193/NeutsCompoundLaw.lean`, `Papers/arxiv_2211_14193/NeutsProcessLaw.lean`, `Papers/arxiv_2211_14193/NeutsEmbeddedTransfer.lean`, `Papers/arxiv_2211_14193/NeutsTransfer.lean`):
  - **Genuine-carrier product probability space and Markov-chain separation witnesses** for $p \ne 1/2$ in the finite-limit regime:
    - `Papers.arxiv_2211_14193.exists_compoundSum_logPareto_one_probSpace` (`ExamplesAndNeuts.lean`, instantiating `exists_compoundSum_probSpace_of_measure` from `NeutsModel.lean`) constructs the concrete probability space $P = (\text{geometricMeasure } \langle 1 - p, \dots \rangle) \otimes (\text{logParetoMeasure } 1)^{\otimes \mathbb{N}}$ on $\mathbb{N} \times (\mathbb{N} \to \mathbb{N})$ with geometric $G'(\omega) = \omega_1$ and i.i.d. $Z_i(\omega) = \max(1, \omega_{2, i}) \sim \text{logParetoMeasure } 1$, and proves that for every $p \in (0, 1)$ with $p \ne 1/2$:
      1. $\lim_{t \to \infty} t P(\ln Z_1 > t) = C = \text{logParetoConst } 1$,
      2. $\lim_{t \to \infty} t P(\ln(\sum_{i=1}^{G'} Z_i) > t) = \frac{p}{1 - p} C \ne C$, and
      3. there exists an environment drift $\mu > 0$ strictly between $C$ and $\frac{p}{1 - p} C$ separating the unscaled and compound thresholds.
    - `Papers.arxiv_2211_14193.exists_beta_separating_neuts_and_catastrophe` (`NeutsTransfer.lean`) lifts this separation directly to genuine Markov chains: for any $p \in (0, 1)$ with $p \ne 1/2$, any influx distribution $\mu_Z$ with $\mu_Z(\{0\}) = 0$ and $\lim_{t \to \infty} t \mu_Z(\ln Z > t) = c \in (0, \infty)$ (covering `logParetoMeasure 1`), there exists deterministic $\beta \in (0, 1)$ separating the single-step catastrophe chain `catastropheKernel ((Measure.dirac β).prod μZ)` from both the compound embedded chain `catastropheKernel ((Measure.dirac β).prod (compoundRandomSumMeasure (geometricMeasure ⟨1 - p, ...⟩) μZ))` and Neuts' chain `neutsKernel ⟨1 - p, ...⟩ ((Measure.dirac β).prod μZ)` (one is null recurrent at every active state $x \ge k_0$ while the other is transient at every state, and vice versa).
  - **Sharp repaired statements & full Markov-chain transfer** (`NeutsModel.lean`–`NeutsTransfer.lean`):
    - `Papers.arxiv_2211_14193.integrable_log_compoundSum_iff` & `integrable_log_compoundGeomMeasure_iff`: prove $E[\ln(\max(1, \sum_{i=1}^{G'} Z_i))] < \infty \leftrightarrow E[\ln Z_1] < \infty$ (Theorem 3 invariance).
    - `Papers.arxiv_2211_14193.tendsto_compoundSum_logTail_zero`, `tendsto_compoundSum_logTail_atTop`, `tendsto_logTail_compoundGeomMeasure_zero`, and `tendsto_logTail_compoundGeomMeasure_atTop`: prove invariance of the $0$-limit and $+\infty$-limit regimes for all $p \in (0, 1)$.
    - `Papers.arxiv_2211_14193.tendsto_sum_Icc_logTail_of_tendsto` and `tendsto_compoundSum_logTail_of_tendsto`: prove $\lim_{t \to \infty} t P(\ln(\sum_{i=1}^m Z_i) > t) = m c$ and the exact geometric compound scaling law $\lim_{t \to \infty} t P(\ln(\sum_{i=1}^{G'} Z_i) > t) = \frac{p}{1 - p} c$.
    - `Papers.arxiv_2211_14193.hasLaw_neutsProcessY_and_embeddedX_of_init_zero`, `thm1_neutsKernel_isRecurrent_of_scaled`, `thm2_neutsKernel_isTransient_of_scaled`, `thm3_neutsKernel_isPositiveRecurrent_iff`, and `neutsKernel_isNullRecurrent_iff` (`NeutsTransfer.lean`, plus `pCat` variants and embedded-chain counterparts in `NeutsEmbeddedTransfer.lean`): prove the full Markov-chain laws of $(Y_n)$ and $(X'_n)$, recurrence/transience/positive-recurrence/null-recurrence equivalences across all states, and Theorems 1–3 transferred to $(Y_n)$ with the exact $\frac{1 - p}{p} \mu$ threshold scaling.
