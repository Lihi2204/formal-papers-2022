# Statistical Properties of the Entropy from Ordinal Patterns (`arXiv:2209.07650v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) of:

> Eduarda T. C. Chagas, Alejandro C. Frery, Juliana Gambini, Magdalena M. Lucini, Heitor S. Ramos,
> and Andrea A. Rey, *"Statistical Properties of the Entropy from Ordinal Patterns"*,
> `arXiv:2209.07650v1` (`https://arxiv.org/abs/2209.07650`),
> DOI `10.1063/5.0118706`, *Chaos: An Interdisciplinary Journal of Nonlinear Science* (2022).

All formal declarations live inside `namespace Papers.arxiv_2209_07650`.

## Scope

This formalization covers all mathematical definitions, exact finite-sample moment identities,
series approximations, univariate and multivariate Delta Methods, asymptotic normality and
consistency theorems, benchmark simplex families, and two-sample entropy hypothesis tests in
Sections 2–5 of `arXiv:2209.07650v1`:

- **Section 2 (`OrdinalPatterns.lean`)**: Bandt–Pompe ordinal pattern symbolization on tie-free
  real-valued time series (`windowSubseq`, `bandtPompeSymbol`, `bandtPompeSymbol_symm_lt_iff`,
  `seriesOrdinalPattern`, `ordinalPatternCount`, `ordinalPatternHist`, `ordinalPatternSimplex`),
  multinomial PMF, count law, and exact moments (`multinomialPmf_eq`,
  `hasLaw_empiricalCounts_multinomialMeasure`, `multinomialCount_mean`, `multinomialCount_var`,
  `multinomialCount_cov_of_ne`, `multinomialCount_corr_of_ne`), multinomial covariance matrix
  `D_p - p pᵀ` (`multinomialCovMatrix`, `posSemidef_multinomialCovMatrix`), multivariate multinomial
  CLTs `√n (p̂ₙ - p) → N(0, D_p - p pᵀ)` (`tendstoInDistribution_multinomialFreq_clt`,
  `tendstoInDistribution_multinomialFreq_clt_of_hasLaw`), and a concrete tie-free Bandt–Pompe
  witness at embedding dimension `D = 3` (`exists_tieFreeSeries_ordinalPatternHist`).
- **Section 3.1 (`ShannonEntropy.lean`)**: natural-base and `[0, 1]`-normalized discrete Shannon
  entropy on finite probability simplices (`simplexShannonEntropy`, `normalizedShannonEntropy`) and
  Bandt–Pompe histograms (`ordinalPatternEntropy`, `normalizedOrdinalPatternEntropy`), sharp range
  bounds `0 ≤ H(p) ≤ ln k`, boundary characterizations (`H(p) = 0` iff `p` is a Dirac point mass;
  `H(p) = ln k` iff `p` is uniform), and the count-form identities
  `H(N / n) = ln n - n⁻¹ ∑ N_l ln N_l` (`finiteShannonEntropy_multinomialFreq_eq`,
  `ordinalPatternEntropy_eq_log_sub`).
- **Section 3.2 (`ExactEntropyMoments.lean`, `ExactEntropyVariance.lean`)**: Hutcheson and Shenton's
  exact finite-sample expectation `E[H(p̂)] = exactEntropyMean n p`
  (`integral_finiteShannonEntropy_multinomialFreq`), diagonal and off-diagonal multinomial
  log-moment reductions (`integral_sq_diag_multinomialMeasure`,
  `integral_mul_log_pair_multinomialMeasure`), and Hutcheson and Shenton's repaired exact
  finite-sample variance `Var[H(p̂)] = exactEntropyVar n p`
  (`variance_finiteShannonEntropy_multinomialFreq`).
- **Sections 3.2–3.3 (`EntropyApproximations.lean`)**: Basharin's first-order mean and variance
  approximations in nats and bits (`basharinMeanNat`, `basharinVarNat`, `basharinMeanBits`,
  `basharinVarBits`), Hutcheson's second- and third-order series approximations
  (`hutchesonSecondOrderMean`, `hutchesonThirdOrderMean`, `hutchesonSecondOrderVar`,
  `hutchesonThirdOrderVar`), variance nonnegativity (`basharinVarNat_nonneg`,
  `hutchesonSecondOrderVar_nonneg`), and a non-degenerate `Fin 3` witness
  (`exists_entropyMoments_witness`).
- **Section 3.4 (`AsymptoticEntropy.lean`)**: univariate and rectangular/square multivariate Delta
  Methods (`univariateDeltaMethod`, `multivariateDeltaMethod`, `multivariateDeltaMethod_square`)
  without nonsingularity assumptions on the Jacobian, the entropy component map
  `h_l(x) = x_l ln x_l` and diagonal Jacobian `Diag(ln p_l + 1)`
  (`hasFDerivAt_entropyComponentMap`), asymptotic covariance matrix `Σ_p = B_p (D_p - p pᵀ) B_pᵀ`
  (`entropyAsympCovMatrix`, `posSemidef_entropyAsympCovMatrix`,
  `tendstoInDistribution_entropyComponents`), equivalence of the upper-triangular, quadratic-form,
  and centered second-moment variance formulas (`asymptoticEntropyVar_eq_sum`,
  `asymptoticEntropyRateVar_eq_centered_sq`), characterization of vanishing asymptotic entropy variance
  (`asymptoticEntropyRateVar_eq_zero_iff`), asymptotic normality and consistency in probability of
  `H(p̂ₙ)` and `H(p̂ₙ) / ln k` (`tendstoInDistribution_shannonEntropy_clt`,
  `tendsto_measureReal_shannonEntropy_sub_ge`, `tendstoInDistribution_normalizedEntropy_clt`), and a
  `Fin 3` witness (`exists_asymptoticEntropy_clt_witness`).
- **Sections 3.4, 4, and 5 (`HypothesisTesting.lean`, `TwoSampleAsymptotics.lean`)**: third-order
  bias-corrected Normal model (`correctedEntropyMean`, `correctedEntropyVar`,
  `tendstoInDistribution_shannonEntropy_sub_correctedMean`), Section 4 error metrics
  (`relativeError`, `logRelativeError`) and benchmark simplex families (`equiprobableSimplex` `P_e`,
  `perturbedTwoSimplex` `P_2`, repaired `halfPerturbedSimplex` `P_H`, `linearSimplex` `P_L`),
  full-support variance positivity characterization
  (`asymptoticEntropyRateVar_pos_iff_normalizedShannonEntropy`), Section 5 two-sample entropy test
  statistics (`ordinalPatternEntropyDiff`, `twoSampleEntropyVar`, `twoSampleStdError`,
  `twoSampleEntropyStatistic`), exact Gaussian interval probability
  (`twoSampleGaussianIntervalProb_eq_cdf`), unilateral and repaired bilateral `p`-values
  (`twoSampleBilateralPValue_eq_measureReal_abs`), plug-in variance rate consistency
  (`tendsto_measureReal_asymptoticEntropyRateVar_sub_ge`), unequal- and equal-horizon two-sample
  CLTs (`tendstoInDistribution_twoSampleShannonEntropy_clt`), Studentized plug-in CLTs
  `ϵ_m → N(0, 1)` (`tendstoInDistribution_twoSampleEntropyStatistic_unequal`,
  `tendstoInDistribution_twoSampleEntropyStatistic_equal`), Pólya uniform CDF convergence
  (`tendsto_sSup_abs_cdf_twoSampleEntropyStatistic_unequal`), and a cross-dimension, unequal-horizon
  witness on `Equiv.Perm (Fin 3)` and `Equiv.Perm (Fin 4)`
  (`exists_twoSampleHypothesisTest_witness`).
- **Formalization notes (`Errata.lean`, `## Formalization Notes`)**: machine-checked counterexamples on
  genuine canonical carriers for six formula and indexing discrepancies in `arXiv:2209.07650v1`.

The empirical Monte Carlo tables/figures of Section 4 (`Sec:Numerical`) and the NOAA GHCN-Daily
temperature dataset analysis of Section 6 (`Sec:Climate`) are observational data/simulation
evaluations and are not formalized as standalone numerical data tables.

## File Map

- `Papers/arxiv_2209_07650.lean`: top-level entry module re-exporting all submodules.
- `Papers/arxiv_2209_07650/OrdinalPatterns.lean`: Section 2 Bandt–Pompe symbolization and
  multinomial model.
- `Papers/arxiv_2209_07650/ShannonEntropy.lean`: Section 3.1 Shannon entropy bounds, extremality,
  and count-form identity.
- `Papers/arxiv_2209_07650/ExactEntropyMoments.lean`: Section 3.2 exact expectation `Eq:ExactMeanH`
  and multinomial log-moment reductions.
- `Papers/arxiv_2209_07650/ExactEntropyVariance.lean`: Section 3.2 repaired exact variance
  `Eq:ExactVarH`.
- `Papers/arxiv_2209_07650/EntropyApproximations.lean`: Sections 3.2–3.3 Basharin first-order and
  Hutcheson second/third-order approximations.
- `Papers/arxiv_2209_07650/AsymptoticEntropy.lean`: Section 3.4 Delta Methods, asymptotic
  covariance matrix, varentropy equivalence, and entropy CLTs.
- `Papers/arxiv_2209_07650/HypothesisTesting.lean`: Sections 3.4–5 bias-corrected Normal model,
  Section 4 benchmark simplices, and Section 5 two-sample test statistics and `p`-values.
- `Papers/arxiv_2209_07650/TwoSampleAsymptotics.lean`: Section 5 two-sample CLTs, Studentized
  plug-in CLTs, Pólya uniform CDF convergence, and cross-dimension non-vacuity witness.
- `Papers/arxiv_2209_07650/Errata.lean`: formal counterexamples for the six compiled-source
  discrepancies.
- `## Formalization Notes`: summary of compiled-source discrepancies and their repaired
  formalizations.

## Formalization Notes

The notes below record six typographical and formula discrepancies identified in the compiled LaTeX
source (`main.tex`, `arXiv:2209.07650v1`, *"Statistical Properties of
the Entropy from Ordinal Patterns"* by E. T. C. Chagas, A. C. Frery, J. Gambini, M. M. Lucini,
H. S. Ramos, and A. A. Rey), together with machine-checked Lean 4 counterexamples in
`Papers/arxiv_2209_07650/Errata.lean` and the repaired declarations used in the formalization.

### 1. Eq. (5) (`main.tex:174`): Missing Minus Sign on Off-Diagonal Multinomial Correlation

- **Source statement (`arXiv:2209.07650v1`, `main.tex:174`)**: For `N ~ Mult(n, p)` and `ℓ ≠ j`,
  Eq. (5) prints the Pearson correlation as
  `ϱ(N_ℓ, N_j) = √((p_ℓ p_j) / ((1 - p_ℓ)(1 - p_j)))`.
- **Note**: Because `Cov(N_ℓ, N_j) = -n p_ℓ p_j < 0` for `ℓ ≠ j` with `p_ℓ, p_j > 0`
  (Eq. (4), `main.tex:173`), the off-diagonal correlation carries a leading minus sign:
  `ϱ(N_ℓ, N_j) = -√((p_ℓ p_j) / ((1 - p_ℓ)(1 - p_j)))`.
- **Lean 4 counterexample**: `erratum_eq5_multinomial_corr` in
  `Papers/arxiv_2209_07650/Errata.lean` proves on `p = (1/2, 1/3, 1/6)` over `Fin 3` for every
  `n > 0` that the true correlation is strictly negative (`-√(1/2)`) and strictly unequal to
  `printedMultinomialCorr p 0 1 = +√(1/2)`.
- **Amended formalization**: `multinomialCount_corr_of_ne` in
  `Papers/arxiv_2209_07650/OrdinalPatterns.lean`.

### 2. `Eq:ExactVarH` (`main.tex:247`): Trinomial Factor in Exact Finite-Sample Variance

- **Source statement (`arXiv:2209.07650v1`, `main.tex:239–249`, `Eq:ExactVarH`)**: Inside the second
  sum over `0 ≤ b ≤ n - 3`, `0 ≤ a ≤ ⌊(n - b - 2)/2⌋`, and `ℓ ≠ j`, the summand is printed as
  `p_ℓ^{n-a-b-1} (1 - p_ℓ)^{a+1} (1 - p_ℓ p_j)^b (ln((n - a - b - 1) / (a + 1)))^2`.
- **Note**: In the trinomial expansion of `(1 - p_ℓ - p_j + p_ℓ + p_j)^b` arising from
  `E[N_ℓ (N_ℓ - 1) N_j (N_j - 1) ...]`, the cell weights for indices `ℓ`, `j`, and `{ℓ, j}ᶜ` are
  `p_ℓ`, `p_j`, and `1 - p_ℓ - p_j`, so the factor is
  `p_ℓ^{n-a-b-1} p_j^{a+1} (1 - p_ℓ - p_j)^b` (symmetric in `ℓ` and `j`).
- **Lean 4 counterexample**: `erratum_exactEntropyVar` in
  `Papers/arxiv_2209_07650/Errata.lean` proves for `n = 3` and `p = (1/2, 1/3, 1/6)` on `Fin 3`
  that `printedExactEntropyVar 3 p` is strictly less than the true variance
  `Var[H(p̂); multinomialMeasure 3 p]` (differing by `(4 / 27) (ln 2)^2`).
- **Amended formalization**: `exactEntropyVar` (`Papers/arxiv_2209_07650/ExactEntropyMoments.lean`)
  and `variance_finiteShannonEntropy_multinomialFreq`
  (`Papers/arxiv_2209_07650/ExactEntropyVariance.lean`).

### 3. Eqs. (14)–(15) (`main.tex:257–258`): Mixed Base-2 and Natural-Log Basharin Approximations

- **Source statement (`arXiv:2209.07650v1`, `main.tex:257–258`, Eqs. (14)–(15))**: With `H(p)`
  defined in natural logarithms (`eq:EntropyMultinomial`, `main.tex:207`) and restricted to
  non-extremal probability vectors differing from Dirac and uniform distributions (`main.tex:213`),
  Eq. (14) (`Eq:FirstOrderMean`) prints `E_1(H(p̂)) = H(p) - (k - 1) / (2 n ln 2)` and Eq. (15)
  (`Eq:FirstOrderVariance`) prints `Var_1(H(p̂)) = (1 / n) [∑_ℓ p_ℓ (ln p_ℓ / ln 2)^2 - H(p)^2]`.
- **Note**: Basharin (1959) formulated Shannon entropy in base-2 bits
  (`H_2(p) = H(p) / ln 2`). In Eqs. (14)–(15), the base-2 conversion factors `ln 2` and `(ln 2)^2`
  remain in one term of each formula while `H(p)` is evaluated in nats.
- **Lean 4 counterexample**: `erratum_eq14_basharin_mean` and `erratum_eq15_basharin_var` in
  `Papers/arxiv_2209_07650/Errata.lean` prove on the non-extremal full-support distribution
  `p = (1/2, 1/3, 1/6)` over `Fin 3` (`0 < H(p) < ln 3`) for every `n > 0` that
  `printedBasharinMean n p` is strictly less than both `basharinMeanNat n p` and
  `basharinMeanBits n p`, and `printedBasharinVar n p` strictly exceeds both `basharinVarNat n p`
  and `basharinVarBits n p`.
- **Amended formalization**: `basharinMeanNat`, `basharinVarNat`, `basharinMeanBits`, and
  `basharinVarBits` in `Papers/arxiv_2209_07650/EntropyApproximations.lean`.

### 4. Eq. (18) (`main.tex:314`): Missing Minus Sign on Off-Diagonal Multinomial Covariance Matrix

- **Source statement (`arXiv:2209.07650v1`, `main.tex:312–315`, Eq. (18))**: The off-diagonal
  (`ℓ ≠ j`) entry of `D_p - p pᵀ` is printed as `p_ℓ p_j`.
- **Note**: Because `(p pᵀ)_{ℓ,j} = p_ℓ p_j` and `(D_p)_{ℓ,j} = 0` for `ℓ ≠ j`, the
  off-diagonal entry of `D_p - p pᵀ` is `-p_ℓ p_j` (consistent with Eq. (4) at `main.tex:173` and
  Eq. (21) at `main.tex:339`).
- **Lean 4 counterexample**: `erratum_eq18_multinomial_cov_matrix` in
  `Papers/arxiv_2209_07650/Errata.lean` proves on `p = (1/2, 1/3, 1/6)` over `Fin 3` that
  `multinomialCovMatrix p 0 1 = -1/6 < 0`, whereas `printedMultinomialCovMatrix p 0 1 = +1/6 > 0`.
- **Amended formalization**: `multinomialCovMatrix` and `multinomialCovMatrix_offDiag` in
  `Papers/arxiv_2209_07650/OrdinalPatterns.lean`.

### 5. Section 4 (`main.tex:424`): Overlapping Midpoint Index `ℓ = k/2` in `P_H`

- **Source statement (`arXiv:2209.07650v1`, `main.tex:424`)**: For even `k = 2m` and `0 < ε < 1/k`,
  the half-perturbed distribution `P_H` is written as `p_ℓ = 1/k - ε` for `ℓ = 1, ..., k/2` and
  `p_ℓ = 1/k + ε` for `ℓ = k/2, ..., k`.
- **Note**: The midpoint index `ℓ = k/2` appears in both index ranges. Summing both ranges
  gives total mass `1 + 1/(2m) + ε > 1`, and overwriting `ℓ = k/2` with the second clause gives
  `(m - 1)(1/(2m) - ε) + (m + 1)(1/(2m) + ε) = 1 + 2ε > 1`; the disjoint partition is
  `ℓ = 1, ..., k/2` and `ℓ = k/2 + 1, ..., k`.
- **Lean 4 counterexample**: `erratum_sec4_half_perturbed_overlap` and
  `erratum_sec4_half_perturbed_overwrite` in `Papers/arxiv_2209_07650/Errata.lean` prove that both
  unmodified readings strictly exceed `1` for every `m > 0` and `ε > 0`.
- **Amended formalization**: `halfPerturbedSimplex` in
  `Papers/arxiv_2209_07650/HypothesisTesting.lean`.

### 6. Section 5 (`main.tex:611, 628–630, 633, 640–641`): Hypothesis Testing Formulas

- **Symmetric interval probability (`main.tex:611, 628–630`, Eq. (32))**: For `W ~ N(μ_W, σ_W^2)`
  and `η > 0`, Eq. (32) (`main.tex:629`) writes `Pr(|W| ≤ η) = 2 Φ((η - μ_W) / σ_W) - 1`, which
  holds when `μ_W = 0` (equal sample horizons `n_x = n_y` and `D_x = D_y` under `H_0`) but omits
  the second term `Φ((η + μ_W) / σ_W)` when `μ_W ≠ 0`
  (`Pr(|W| ≤ η) = Φ((η - μ_W) / σ_W) + Φ((η + μ_W) / σ_W) - 1`), as occurs under
  `H_0 : H(p_x) = H(p_y)` whenever `n_x ≠ n_y`. Counterexample:
  `erratum_sec5_interval_prob_asymmetric` in `Papers/arxiv_2209_07650/Errata.lean` instantiates
  `p_x = p_y = (1/2, 1/3, 1/6)` over `Fin 3` (`0 < H(p_x) < ln 3`, `H(p_x) = H(p_y)`), unequal
  sample sizes `n_x = 4`, `n_y = 8`, and `η = 1`, proving `μ_W = -637 / 3072 < 0`, `σ_W^2 > 0`,
  and `twoSampleGaussianIntervalProb μ_W v_W 1 < printedTwoSampleGaussianIntervalProb μ_W v_W 1`.
  Amended in `twoSampleGaussianIntervalProb_eq_cdf`
  (`Papers/arxiv_2209_07650/HypothesisTesting.lean`).
- **Bilateral `p`-value sign (`main.tex:633`)**: `main.tex:633` prints `2(1 - Φ(ϵ))` without
  absolute value around `ϵ`, yielding values strictly greater than `1` whenever `ϵ < 0`; the
  two-sided Gaussian `p`-value is `2(1 - Φ(|ϵ|))`. Counterexample:
  `erratum_sec5_bilateral_pvalue_neg` in `Papers/arxiv_2209_07650/Errata.lean`. Amended in
  `twoSampleBilateralPValue` and `twoSampleBilateralPValue_eq_measureReal_abs`
  (`Papers/arxiv_2209_07650/HypothesisTesting.lean`).
- **Plug-in `p̂` in deterministic mean parameter (`main.tex:640–641`)**: `main.tex:640–641` writes
  the empirical histogram `p̂` inside `μ_{n, p̂}` in the asymptotic normal law
  `H(p̂) ~ N(μ_{n, p}, σ^2_{n, p})` (whereas `main.tex:601–603` states `μ_{n, p}`). Because
  `μ_{n, p}` expands around `H(p)`, replacing `p` by `p̂_n` cancels the leading `H(p̂_n)` term in
  `H(p̂_n) - μ_{n, p̂_n}` and leaves only `O_P(n⁻¹)` bias terms, collapsing the `√n`-rescaled
  statistic asymptotically to `0` as well as shifting finite-sample Gaussian locations:
  - *Asymptotic collapse to `N(0, 0)`*: `erratum_sec5_plugin_mean_degenerate` (with concrete
    i.i.d. witness `exists_erratum_sec5_plugin_mean_witness` for `pluginCenteredEntropy`) in
    `Papers/arxiv_2209_07650/Errata.lean` proves for i.i.d. draws from
    `categoricalMeasure errataSimplex3` on `Fin 3` that all empirical cell frequencies are
    strictly positive with probability tending to `1`, while
    `√n (H(p̂_n) - μ_{n, p̂_n})` converges in probability to `0` and in distribution to the
    degenerate law `N(0, 0)` (`gaussianReal 0 0`) rather than the non-degenerate normal limit
    `N(0, σ^2_p)` (`gaussianReal 0 (asymptoticEntropyRateVarNNReal errataSimplex3)`).
  - *Finite-sample location shift*: `erratum_sec5_plugin_mean_finite_sample` in
    `Papers/arxiv_2209_07650/Errata.lean` proves on `Fin 3` with `n = 4`, `p = (1/2, 1/3, 1/6)`,
    and full-support empirical counts `k = ![1, 1, 2]` (`p̂ = (1/4, 1/4, 1/2)`) that
    `μ_{4, p} < μ_{4, p̂}` and `N(μ_{4, p̂}, σ^2_{4, p}) ≠ N(μ_{4, p}, σ^2_{4, p})`.
  Amended in `tendstoInDistribution_shannonEntropy_sub_correctedMean`
  (`Papers/arxiv_2209_07650/HypothesisTesting.lean`) and
  `tendstoInDistribution_twoSampleShannonEntropy_corrected_clt`
  (`Papers/arxiv_2209_07650/TwoSampleAsymptotics.lean`).

## Source & Attribution

- **Title**: *Statistical Properties of the Entropy from Ordinal Patterns*
- **Author(s)**: Eduarda T. C. Chagas, Alejandro. C. Frery, Juliana Gambini, Magdalena M. Lucini,
  Heitor S. Ramos, and Andrea A. Rey
- **Copyright**: Copyright © 2022 Eduarda T. C. Chagas, Alejandro. C. Frery, Juliana Gambini,
  Magdalena M. Lucini, Heitor S. Ramos, and Andrea A. Rey (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.07650 (`arXiv:2209.07650v1`);
  DOI: https://doi.org/10.1063/5.0118706;
  *Chaos: An Interdisciplinary Journal of Nonlinear Science* (2022).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`)
  (`https://creativecommons.org/licenses/by/4.0/`, legal code:
  `https://creativecommons.org/licenses/by/4.0/legalcode`).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see `https://creativecommons.org/licenses/by/4.0/legalcode`).
- **Modifications / Adaptation Notice**: These Lean 4 modules in `Papers/arxiv_2209_07650/`
  (`Papers/arxiv_2209_07650.lean` and its submodules) and companion `README.md` files
  are an AI-generated mathematical formalization adapted from the source preprint (with six
  typographical/formula discrepancies in the preprint repaired as documented in `## Formalization Notes`). No
  endorsement by or affiliation with the original authors or copyright holders is implied.
