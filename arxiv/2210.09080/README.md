# Statistics of High-Throughput Characterization of Microbial Interactions (`arXiv:2210.09080v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, statistical models, estimators, asymptotic
limits, identifiability theorems, ordinary differential equation bounds, and signed-network
comparison theory in William Krinsman's dissertation (`arXiv:2210.09080v1`), verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

- **Title**: *Statistics of High-Throughput Characterization of Microbial Interactions*
- **Author**: William Krinsman (`arXiv:2210.09080v1`, 2022)

The notes below record mathematical statement and proof-step discrepancies encountered while
formalizing the compiled LaTeX source of `arXiv:2210.09080v1` in Lean 4. For each item below, the
formalization includes both a compiling counterexample to the literal compiled statement (or
intermediate identity) on canonical carriers and a proof of the repaired mathematical statement
under standard Lean axioms.

---

### 1. Nonzero Leading Coefficient in the Rational Power Limit (`initial_droplet/bounds.tex:22–26`, `lem:simple_lhospital`)

- **Compiled source**: Lemma 3.2 (`lem:simple_lhospital`) states that for any
  $\alpha, c, y_1, y_2 \in \mathbb{R}$,
  $$\lim_{x \to \infty} \left(\frac{\alpha x + y_1}{\alpha x + y_2}\right)^c = 1.$$
- **Note**: When $\alpha = 0$, the ratio $(\alpha x + y_1)/(\alpha x + y_2) = y_1 / y_2$ is
  independent of $x$. In particular, for $\alpha = 0, c = 1, y_1 = 2, y_2 = 1$, the expression is
  identically $2$ for all $x \in \mathbb{R}$ and does not converge to $1$.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2210_09080.simple_lhospital_counterexample_alpha_zero`
    (`Papers/arxiv-2210.09080/StirlingBounds.lean`).
  - Amended theorem: `Papers.arxiv_2210_09080.simple_lhospital_tendsto` adds $\alpha \neq 0$
    (satisfied with $\alpha > 0$ at every downstream invocation in Lemma 3.3 and Chapter 3).

---

### 2. Missing Exponential on the `hNBDM` Robbins Remainder (`initial_droplet/dens_het.tex:190–222`, `eq:hNBDM_fudge_factor`)

- **Compiled source**: Equation `eq:hNBDM_fudge_factor` (`initial_droplet/dens_het.tex:219`)
  writes the final multiplicative factor of the `hNBDM`-to-`hPoMu` likelihood ratio as
  $\mathscr{R}_{\mathrm{hNBDM}}(\zeta S \vec{f}, \vec{n})$, where `eq:hNBDM_Robbins`
  (`:226–227`) defines $\mathscr{R}_{\mathrm{hNBDM}}$ additively as
  $\mathscr{R}_{\mathrm{NB}}(\zeta S, n) + \mathscr{R}_{\mathrm{DM}}(\zeta S \vec{f}, \vec{n})$
  (and `eq:hNBDM_log_fudge` at `:318` takes the logarithm to obtain $+\mathscr{R}_{\mathrm{hNBDM}}$).
- **Note**: Because $\mathscr{R}_{\mathrm{hNBDM}}$ is the logarithmic Stirling remainder,
  the multiplicative likelihood-ratio identity requires $\exp(\mathscr{R}_{\mathrm{hNBDM}})$. At
  $S = 1, f = 1, \lambda = 1, \zeta = 1$, and $n = 0$, $\mathscr{R}_{\mathrm{hNBDM}} = 0$, so the
  un-exponentiated right-hand side equals $0$ whereas the exact likelihood ratio is $e / 2 > 0$.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2210_09080.hnbdm_fudge_factor_unexponentiated_counterexample`
    (`Papers/arxiv-2210.09080/WorkingModelLimits.lean`).
  - Amended theorem: `Papers.arxiv_2210_09080.hnbdm_lr_fudge_factor` multiplies by
    `Real.exp (robbinsRemHNBDM ...)`, matching `Papers.arxiv_2210_09080.hnbdm_log_lr_fudge`.

---

### 3. Sample-Size Factor $D$ in Pairwise Pearson Divergence (`data_throughput/pairwise.tex:125–147`, `eq:unconditional_pairwise_pearson_divergence`)

- **Compiled source**: Equations `eq:unconditional_pearson_divergence_vectors` and
  `eq:unconditional_pairwise_pearson_divergence` state that the Pearson categorical
  divergence of $D^{-1} \hat{M}^{(s_1, s_2)}$ relative to $D^{-1} M^{(s_1, s_2)}$ equals the
  unscaled Pearson $\chi^2$ statistic
  $$\sum_{i=0}^1 \sum_{j=0}^1 \frac{(\hat{M}^{(s_1,s_2)}_{i,j} - M^{(s_1,s_2)}_{i,j})^2}{M^{(s_1,s_2)}_{i,j}}.$$
- **Note**: Substituting $p = D^{-1}\hat{M}$ and $q = D^{-1}M$ into
  $\sum_k (p_k - q_k)^2 / q_k$ yields $D^{-1} \sum_{i,j} (\hat{M}_{i,j} - M_{i,j})^2 / M_{i,j}$,
  which differs from the Pearson $\chi^2$ test statistic by a factor of $D$ whenever $D \neq 1$
  (compare `data_throughput/global.tex:144`, where the factor $D$ is included explicitly).
- **Counterexample and formalization**:
  - Counterexample ($D = 2$):
    `Papers.arxiv_2210_09080.pairwise_pearson_divergence_scaling_counterexample`
    (`Papers/arxiv-2210.09080/ThroughputHeterogeneity.lean`).
  - Amended identities: `Papers.arxiv_2210_09080.pearsonCatDiv_mul_scaling` and
    `Papers.arxiv_2210_09080.pearsonCatDiv_smul_inv_eq` prove
    $D \cdot D_{\chi^2}(D^{-1}\hat{M}, D^{-1}M) = \sum_{i,j} (\hat{M}_{i,j} - M_{i,j})^2 / M_{i,j}$.

---

### 4. Nonnegativity of $\varepsilon$ in the DeltaCon Neumann-Series Bound (`network_comparison/lemmas.tex:191–194`, `lem:deltacon`)

- **Compiled source**: Lemma 8.5 (`lem:deltacon`) states that any choice of
  $\varepsilon < (1 + \|\mathbf{A}\|_\infty)^{-1}$ suffices for the Neumann series
  $(\mathbf{I} - \mathbf{W})^{-1}$ with
  $\mathbf{W} = \frac{\varepsilon}{1-\varepsilon^2}\mathbf{A} - \frac{\varepsilon^2}{1-\varepsilon^2}\mathbf{D}$
  to converge (factoring $\varepsilon$ out of an absolute value as $\varepsilon / (1 - \varepsilon^2)$
  at `:212–215`).
- **Note**: Without $0 \le \varepsilon$, negative values of $\varepsilon$ satisfy
  $\varepsilon < (1 + \|\mathbf{A}\|_\infty)^{-1}$ while violating spectral-radius convergence. For
  the $2 \times 2$ off-diagonal matrix $\mathbf{A} = \begin{pmatrix} 0 & -2 \\ -2 & 0 \end{pmatrix}$
  ($\|\mathbf{A}\|_\infty = 2$) and $\varepsilon = -1/3 < 1/3$, one has
  $\mathbf{W} = \begin{pmatrix} 1/4 & 3/4 \\ 3/4 & 1/4 \end{pmatrix}$, so $\mathbf{W}\mathbf{1} = \mathbf{1}$
  and $\mathbf{I} - \mathbf{W}$ is not invertible.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2210_09080.deltacon_neg_eps_counterexample`
    (`Papers/arxiv-2210.09080/NetworkDissimilarities.lean`).
  - Amended theorem: `Papers.arxiv_2210_09080.deltacon_neumann_converges` assumes
    $0 \le \varepsilon$ and $\varepsilon < (1 + \|\mathbf{A}\|_\infty)^{-1}$ (satisfied by the
    mixed-sign default parameter $\varepsilon = (2 + \|\mathbf{A}\|_\infty)^{-1} > 0$ in
    `eq:mixed_sign_deltacon_epsilon`, proved in
    `Papers.arxiv_2210_09080.deltaConDefaultEps_converges`, while `deltacon_sharp_pos` and
    `deltacon_sharp_neg` establish sharpness at the upper endpoint).

---

### 5. Parenthetical Converse Questions for Minimum-at-Full-Erasure Characterizations (`network_comparison/technical_details.tex:458–462, 470, 493–497`)

- **Compiled source**: Around `eq:monotonic_dissimilarity_min` (`:458–462`) and
  `eq:double_penalization_min` (`:493–497`), the text proves/claims the forward implications
  and asks parenthetically `"(is it also equivalent to?)"` whether attaining the minimum at full
  erasure of trivial (respectively non-trivial) sign disagreements characterizes monotonicity
  (respectively strong double penalization); footnote `:470` similarly asks whether the
  unrestricted disagreement-erasure clause alone could fail monotonicity.
- **Note**: All three converse implications fail on $2 \times 2$ signed matrices when there
  are at least two disagreeing edges, because attaining a global minimum at full erasure does not
  prevent an intermediate single-edge erasure from increasing dissimilarity.
- **Counterexamples & forward theorems**:
  - Counterexamples: `Papers.arxiv_2210_09080.claims1_2fn_4_counterexamples`
    (`Papers/arxiv-2210.09080/DoublePenalization.lean`).
  - Forward implications and exact maximum equivalences:
    `Papers.arxiv_2210_09080.IsMonotonicDissimilarity.isLeast_fullErasure`,
    `Papers.arxiv_2210_09080.SatisfiesStrongDPP.isLeast_fullDisagreementErasure`, and
    `Papers.arxiv_2210_09080.max_characterizations_iff`.

---

### 6. Monotonicity and Strong Double Penalization for Arbitrary Matrix Metrics (`network_comparison/technical_details.tex:548–550`)

- **Compiled source**: The claim at `network_comparison/technical_details.tex:548–550` states that
  any dissimilarity $\mathscr{D}(\mathcal{G}_1, \mathcal{G}_2) = d(\mathbf{A}_{\mathcal{G}_1}, \mathbf{A}_{\mathcal{G}_2})$
  induced by an arbitrary metric $d$ on $\mathbb{R}^{[S] \times [S]}$ is monotonic and satisfies
  the strong double penalization principle.
- **Note**: Metric-space axioms alone do not couple the metric topology to coordinate axes or
  sign orthants:
  1. Pulling back the $\ell^\infty$ metric on $\mathbb{R}^{2 \times 2}$ along an invertible shear
     $(A_{0,0}, A_{0,1}) \mapsto (A_{0,0} + 2 A_{0,1}, A_{0,1})$ yields a metric
     (`shearedL1MetricSpace`) that fails monotonicity.
  2. Pulling back $\ell^\infty$ along $A_{i,j} \mapsto (|A_{i,j}|, \frac{1}{3} A_{i,j})$ yields a
     metric (`magBiasedMetricSpace`) that is monotonic yet fails both weak and strong double
     penalization (`dist(E_{00}, -E_{00}) = 2/3 < 1 = dist(0, -E_{00})`).
- **Counterexample and formalization**:
  - Counterexamples: `Papers.arxiv_2210_09080.claim5_metric_counterexamples`
    (`Papers/arxiv-2210.09080/OrthantMonotonicity.lean`).
  - Amended criterion: `Papers.arxiv_2210_09080.orthantMonotone_satisfiesStrongDPP` proves strong
    double penalization for any coordinatewise-monotone aggregation of orthant-monotone single-edge
    penalties, instantiated for entrywise $L_1$, Frobenius, and signed Matusita distances in
    `Papers.arxiv_2210_09080.entrywiseL1_frobenius_matusita_satisfiesStrongDPP`.

---

### 7. Jordan Conic Combinations with Network-Dependent Weights (`network_comparison/technical_details.tex:566–580`)

- **Compiled source**: Three claims at `network_comparison/technical_details.tex:566–580` assert
  that conic combinations $c_1 d(\mathcal{G}_1^+, \mathcal{G}_2^+) + c_2 d(\mathcal{G}_1^-, \mathcal{G}_2^-)$
  and $c_1 \mathcal{S}(\mathcal{G}_1^+, \mathcal{G}_2^+) + c_2 \mathcal{S}(\mathcal{G}_1^-, \mathcal{G}_2^-)$
  preserve strong double penalization and sparsity-savviness when $c_1, c_2 \ge 0$ `"are allowed to
  depend on"` $\mathcal{G}_1$ and $\mathcal{G}_2$.
- **Note**: Allowing $c_1(\mathcal{G}_1, \mathcal{G}_2), c_2(\mathcal{G}_1, \mathcal{G}_2) \ge 0$
  to vary arbitrarily with the input networks lets edge erasure alter the weights in the opposite
  direction of the component monotonicity inequality, breaking monotonicity, weak/strong double
  penalization, and sparsity-savviness even when $d$ is entrywise $L_1$ distance and $\mathcal{S}$
  is unsigned Jaccard similarity.
- **Counterexample and formalization**:
  - Counterexamples: `Papers.arxiv_2210_09080.variable_weights_claims7_8_9_counterexamples`
    (`Papers/arxiv-2210.09080/OrthantMonotonicity.lean`).
  - Constant-weight theorem: `Papers.arxiv_2210_09080.constWeighted_jordan_claims7_8_9` proves all
    three claims for constant $c_1, c_2 \ge 0$.
  - Direct theorems for the paper's normalized objectives:
    `Papers.arxiv_2210_09080.mixedSignJaccard_strongDPPSim_and_sparsitySavvy`,
    `Papers.arxiv_2210_09080.weightedMixedSignJaccard_strongDPPSim_and_not_sparsitySavvy`, and
    `Papers.arxiv_2210_09080.relativeL1Error_first_arg_dpp`.

---

### 8. Intermediate Preimage Identity in the Proof of Lemma 8.7 (`network_comparison/technical_details.tex:711–714`, `eq:Y_is_f_sigma`)

- **Compiled source**: Lemma 8.7 (`lem:1`, `:701–704`) states that if $\mathbb{I}_Y : X \to [0, 1]$
  is the monotone non-decreasing pointwise limit of continuous functions $f_n : X \to [0, 1]$, then
  $Y$ is open and $F_\sigma$. Its proof (`eq:Y_is_f_sigma`, `:712–714`) writes the
  intermediate identity $Y = \bigcup_{n=1}^\infty f_n^{-1}(\{1\})$ (and similarly `:802` writes
  $\xi_0 \equiv 1$ in place of $\xi_{t_0} = \xi_1 \equiv 1$ for $t_n = 2^{-n}$).
- **Note**: While Lemma 8.7 itself is true on every topological space, a monotone sequence
  $f_n \uparrow \mathbb{I}_Y$ can approach $1$ strictly from below on $Y$ without ever attaining
  $1$: for $X = \mathbb{R}$, $Y = \mathbb{R}$, and $f_n(x) = 1 - 2^{-(n+1)}$, one has
  $\bigcup_n f_n^{-1}(\{1\}) = \emptyset \neq Y$.
- **Counterexample and formalization**:
  - Counterexample to `eq:Y_is_f_sigma`:
    `Papers.arxiv_2210_09080.preimage_singleton_one_iUnion_counterexample`
    (`Papers/arxiv-2210.09080/UncensoringTopology.lean`).
  - Full proof of Lemma 8.7 via $Y = \bigcup_n f_n^{-1}([1/2, 1])$ (and dyadic uncensoring with
    $\xi_1 \equiv 1$ and $\xi_t \to \mathbb{I}_{U^c}$ as $t \to 0^+$):
    `Papers.arxiv_2210_09080.isOpen_and_isFσ_of_monotone_tendsto_indicator` and
    `Papers.arxiv_2210_09080.isMonotoneUncensoring_dyadicUncensoring`.

## Source & Attribution

- **Title**: *Statistics of High-Throughput Characterization of Microbial Interactions*
- **Author(s)**: William Krinsman (William Edward Krinsman)
- **Copyright**: Copyright © 2022 by William Edward Krinsman (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2210.09080 (`arXiv:2210.09080v1`; Ph.D. dissertation in
  Biostatistics, University of California, Berkeley, Spring 2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint
  (`arXiv:2210.09080v1`). Mathematical statements and proofs have been translated and formalized in
  Lean 4; no endorsement by or affiliation with the original author or copyright holder is implied.

## Scope

- **Mathematical coverage**: Covers the mathematical content of Chapters 1–8 and Appendices A.1–A.3
  inside `namespace Papers.arxiv_2210_09080`. Empirical Monte Carlo histograms, heatmaps, kernel
  density plots, survival-curve plots, and simulated trajectory plots in the experimental `Results`
  sections are computational benchmarks rather than mathematical theorems and are outside the scope
  of deductive formalization.
- **Formalization notes**: Eight statement or proof-step discrepancies in `arXiv:2210.09080v1`
  (such as $\alpha \neq 0$ in Lemma 3.2, `Real.exp` on the `hNBDM` Robbins remainder, the $D$
  scaling factor in pairwise Pearson divergence, $0 \le \varepsilon$ in Lemma 8.5, and counterexamples
  to parenthetical converse and variable-weight conic claims in Chapter 8) are documented with
  compiling counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

| Module | Chapters / Source Sections | Mathematical Content |
|:--- |:--- |:--- |
| `Papers/arxiv-2210.09080.lean` | Umbrella | Public re-export of all 16 paper modules |
| `Papers/arxiv-2210.09080/Defs.lean` | Ch. 1–8 | Shared carriers, working-model measures (`hPoMu`, `ghNBDM`, `hNBDM`, `hPoDM`, `hNBMu`, `hTPMH`), gluttonous/picky support groups, conditional sample moments, signed network matrices & skeletons |
| `Papers/arxiv-2210.09080/MarkovProjections.lean` | Ch. 1–3 (`motivation/how.tex`, `introduction/*`, `initial_droplet/hierarchical.tex`) | Pairwise screening count $\binom{S}{2} + S = S(S+1)/2$, discrete-time Markov droplet/batch/experiment likelihoods, gLV support invariance, count-categorical disintegration, `hPoMu` & `hNBDM` product factorizations, and 12 projected support-group estimands |
| `Papers/arxiv-2210.09080/StirlingBounds.lean` | Ch. 3 (`initial_droplet/bounds.tex`) | Continuous Robbins–Gordon bounds on $(0, \infty)$, Lemmas 3.1–3.5 (factorial/Gamma ratio bounds, rational power & exponential-ratio limits, fudge function $\Phi$), and vector Robbins functions $\underline{\mathscr{R}}, \overline{\mathscr{R}}$ |
| `Papers/arxiv-2210.09080/CumulantsMoments.lean` | Ch. 3 (`failures.tex`, `ghnbdm.tex`, `cumulants.tex`) | Scalar/vector overdispersion, Lemmas 3.6–3.10 (hierarchical Multinomial & Dirichlet-Multinomial total expectation, variance, covariance), closed-form variances & covariances of all 5 working models, and concentration limits |
| `Papers/arxiv-2210.09080/WorkingModelLimits.lean` | Ch. 3–4 (`hpomu.tex`, `without_repl.tex`, `comp_het.tex`, `dens_het.tex`, `model_comparison/llr.tex`) | Binomial-to-Poisson limit, sequential pool depletion, exact likelihood & log-likelihood ratios vs. `hPoMu`, Robbins remainder sandwiches, strictly tighter marginal `hNBDM` bounds, and pointwise PMF convergence to `hPoMu` |
| `Papers/arxiv-2210.09080/ThroughputHeterogeneity.lean` | Ch. 5 (`data_throughput/*`) | Sample gluttonous/picky droplet subsets, strain-count strata, expected throughputs, Pearson categorical divergence (`chiSqDiv` bridge), and global picky & pairwise gluttonous goodness-of-fit statistics |
| `Papers/arxiv-2210.09080/HeterogeneityEstimators.lean` | Ch. 6 (`density_plugin.tex`, `frequencies.tex`) | Conditional sample-moment SLLN helpers, density-concentration ($\zeta_D$) and strain-frequency ($\vec{f}$) plug-in estimators and `[0, ∞]` effective estimands, prior-mixture invariance, and consistency |
| `Papers/arxiv-2210.09080/CompositionalPlugin.lean` | Ch. 6 (`compositional_plugin.tex`) | Dirichlet-Multinomial variance/covariance inversions, frequency-weighted convex combinations, thresholded `[0, ∞]` compositional-concentration ($\zeta_C$) plug-in & effective estimands, recovery, consistency, and frequency-free proxies |
| `Papers/arxiv-2210.09080/HeterogeneityMle.lean` | Ch. 6 (`density_mle.tex`, `compositional_mle.tex`) | Tail-count Fubini rearrangements, Negative-Binomial and conditional Dirichlet-Multinomial batch log-likelihoods, score derivatives, global rate MLE $\hat{\lambda} = \bar{n}$, and profile stationary equations |
| `Papers/arxiv-2210.09080/LogRatioIdentifiability.lean` | Ch. 7 (`estimand_definitions.tex`, `observed_estimands.tex`, `estimator_definitions.tex`, `confounding.tex`, `identifiability.tex`) | Full vs. observed data models, commutative-diagram identifiability, no-spontaneous-generation & no-censoring support invariance, geometric & stratified log-ratio ATEs, Lemmas 7.1–7.4, consistency, and oracle sample non-coincidence |
| `Papers/arxiv-2210.09080/ArithmeticLogRatios.lean` | Ch. 7 (`hPoMu.tex`, `arithmetic.tex`, `heuristic.tex`, `multi_batch.tex`) | Corollaries 1–2 (`modifiedEin` closed-form `hPoMu` conditional moments), arithmetic log-ratio ATEs, two-way Jensen non-comparability, Lemmas 7.5–7.7, heuristic log-ratios, and multi-batch convex aggregation with $L_1$ link & missing-data averaging |
| `Papers/arxiv-2210.09080/NetworkDissimilarities.lean` | Ch. 8 (`definitions.tex`, `dissimilarity.tex`, `methods.tex`, `lemmas.tex`) | Signed network skeletons, Jordan decomposition, block direct sums, shift/swap/flip attacks, entrywise $L_1$ relative error, sparsity-adjusted mixed-sign Spearman correlation (Lemmas 8.1–8.4), unweighted/weighted mixed-sign Jaccard & FDR/FMR, and mixed-sign DeltaCon distance (Lemmas 8.5–8.6) |
| `Papers/arxiv-2210.09080/DoublePenalization.lean` | Ch. 8 (`introduction.tex`, `technical_details.tex:1–545`) | Node correspondences, extrema duality, single-edge sign taxonomy (`9 / 6 / 4` counts), `spokeGraph` star $K_{1,3}$ composability, weak/strong double penalization, monotonicity, sparsity-savviness, and equivalence with simultaneous Jordan monotonicity |
| `Papers/arxiv-2210.09080/OrthantMonotonicity.lean` | Ch. 8 (`technical_details.tex:546–670`) | Sheared and magnitude-biased matrix-metric counterexamples, orthant-monotone and constant-weight Jordan conic criteria, unsigned-projection failure, Jaccard & `relativeL1Error` double penalization, and continuous quadrant double penalization |
| `Papers/arxiv-2210.09080/UncensoringTopology.lean` | Ch. 8 (`technical_details.tex:671–841`) | Locally compact Polish generalized edge spaces, Polish compact-open topology on $C(E, \mathbb{R})$, Lemmas 8.7–8.9 & Corollary 3 (monotone indicator limits, $\sigma$-compact $\leftrightarrow F_\sigma$, Urysohn open approximation), and continuous dyadic monotone uncensorings |
| `Papers/arxiv-2210.09080/CarryingCapacityOls.lean` | App. A.1–A.3 (`diffeq.tex`, `simulation.tex`, `parametric_estimator.tex`) | Carrying-capacity microbial growth ODEs, Grönwall forward invariance of $\sum_\sigma n^{(\sigma)} \le K$, Marino-model counterexamples, sign-preserving Euler kernel $\varphi$, relic-DNA & spike-in PCR Jensen bias, and gLV conditional expectation & OLS recovery |
