# Formalization of *Entropic CLT for Order Statistics* (`arXiv:2205.04621v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This repository contains a self-contained, zero-`sorry` Lean 4 formalization of the paper
**Entropic CLT for Order Statistics** (`arXiv:2205.04621v1`) by Martina Cardone, Alex Dytso,
and Cynthia Rush, placed in `namespace Papers.arxiv_2205_04621`. All definitions, intermediate
lemmas, propositions, main entropic CLT theorems, sharp repairs of five intermediate source
statements (with explicit counterexamples to the literal source expressions), and both heavy-tailed
and $L^m$-unbounded counterexample distributions (`eq:Den2`, `eq:Den1`, and Cauchy) are proved
under standard Lean axioms.

## Source & Attribution

- **Title**: *Entropic CLT for Order Statistics*
- **Author(s)**: Martina Cardone, Alex Dytso, Cynthia Rush
- **Copyright**: Copyright © 2022 Martina Cardone, Alex Dytso, Cynthia Rush (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.04621 (`arXiv:2205.04621v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

During formal verification of `ISIT_2021_Extended_v4.tex`
(`arXiv:2205.04621v1`), the headline results—Theorem 1 (`thm:EntroVers`) and Example 2
(`eq:Den1`, proving $D(X_{(np)} \| G_{n,p}) = \Theta(1/n)$ even when $f \notin L^m$ for any
$m > 1$)—as well as the heavy-tailed counterexamples in Section IV-A (`eq:Den2` and Cauchy) are
verified to be true. Five intermediate algebraic/asymptotic expressions in the manuscript require
minor quantitative repairs; for each, we formalize an explicit counterexample to the literal
source formula alongside the sharp repaired bound and prove all downstream consequences:

1. **Variance denominator of uniform order statistics** (`eq:Mean_and_variance_Uk`,
   `ISIT_2021_Extended_v4.tex:163`, and `cor:T2asymptotic` proof, `ISIT_2021_Extended_v4.tex:457`):
   The manuscript prints $\operatorname{Var}(U_{(k)}) = \frac{k(n - k + 1)}{(n + 1)(n + 2)^2}$
   (swapping the exponents on $n+1$ and $n+2$). The exact variance of
   $U_{(k)} \sim \mathrm{Beta}(k, n + 1 - k)$ is
   $\frac{k(n + 1 - k)}{(n + 1)^2(n + 2)}$.
   - Counterexample: `Papers.arxiv_2205_04621.not_eq_Mean_and_variance_Uk_paper`
   - Repaired exact identities: `Papers.arxiv_2205_04621.variance_id_betaMeasure_orderStat`,
     `Papers.arxiv_2205_04621.variance_orderStatistic_uniformMeasure`

2. **Uniform order-statistic differential entropy expansion** (`lem:uniform_entropy` /
   `eq:approximation_of_h(u)` and `ISIT_2021_Extended_v4.tex:361–368`):
   Shifting the log-variance term $\frac{1}{2}\log\bigl(2\pi e \frac{p(1-p)}{n}\bigr)$ to
   $\frac{1}{2}\log\bigl(2\pi e \frac{(p - 1/n)(1 - p)}{n}\bigr)$ introduces a
   $\frac{1}{2}\log\bigl(1 - \frac{1}{pn}\bigr)$ term whose $1/n$ coefficient does not vanish,
   and the Binet remainder contributes $\frac{1}{6n(p - 1/n)}$ when $p \ne 1/2$. Consequently,
   the literal approximation error is $\Theta(1/n)$ rather than $O(1/n^2)$ at $p = 1/2$. The sharp
   repaired asymptotic expansions restore both omitted terms and still deliver $K_1 = O(1/n)$.
   - Counterexamples: `Papers.arxiv_2205_04621.not_betaDiffEntropy_paper_approx_half`,
     `Papers.arxiv_2205_04621.not_betaDiffEntropy_paper_approx_rational`,
     `Papers.arxiv_2205_04621.not_betaDiffEntropy_sub_gaussian_isBigO_sq_half`
   - Repaired expansions & $K_1$ bound: `Papers.arxiv_2205_04621.entropyAuxT_asymptotic`,
     `Papers.arxiv_2205_04621.betaDiffEntropy_shifted_asymptotic`,
     `Papers.arxiv_2205_04621.betaDiffEntropy_asymptotic_repaired`,
     `Papers.arxiv_2205_04621.klGapK1_isBigO_of_bounded_offset`

3. **Quantile mean-squared error bound** (`lem:term_T2` / `lem:termT2_1`,
   `ISIT_2021_Extended_v4.tex:382–383`):
   On $U \sim \mathrm{Uniform}(0, 1)$, the local second-derivative constant $C_{p,\varepsilon}$ is
   $0$, so the literal upper bound $\mathbb{E}[(F^{-1}(U_{(k)}) - F^{-1}(p))^2] \le
   \frac{p(1-p)}{f(F^{-1}(p))^2(n+1)} + C_{p,\varepsilon} O(n^{-3/2})$ reduces to
   $\frac{p(1-p)}{f(F^{-1}(p))^2(n+1)}$, which is strictly smaller than the exact MSE
   $\frac{k(n+1-k)}{(n+1)^2(n+2)} + \bigl(\frac{k}{n+1} - p\bigr)^2$ for $n \ge 2$ at $p = 1/4,
   k = 1$. Additionally, $[p - \varepsilon, p + \varepsilon] \subset (0, 1)$ requires
   $p + \varepsilon < 1$. Including the exact mean-shift square $\frac{p^2}{f(F^{-1}(p))^2(n+1)^2}$,
   the truncated second-moment remainder, and the Marchal–Arbel exponential tail yields sharp upper
   and lower bounds and $K_2 = O(1/\sqrt{n})$.
   - Counterexample: `Papers.arxiv_2205_04621.not_lem_term_T2_paper_uniform`
   - Repaired bounds & $K_2$ asymptotic: `Papers.arxiv_2205_04621.quantile_mse_le_repaired`,
     `Papers.arxiv_2205_04621.quantile_mse_ge_repaired`,
     `Papers.arxiv_2205_04621.quantile_mse_le_asymptotic_repaired`,
     `Papers.arxiv_2205_04621.klGapK2_isBigO_of_bounded_offset`

4. **Central Beta moment ratio limit** (`lem:BOund_On_Moments` / `eq:limit_of_C`,
   `ISIT_2021_Extended_v4.tex:436, 1226`):
   The rescaled moment ratio $C(n, k)$ converges to $(p(1-p))^{-(q/r)}$ (not $(p(1-p))^{q/r}$)
   as $k/n \to p \in (0, 1)$, and diverges to $+\infty$ rather than converging to $0$ as $p \to 0^+$.
   - Counterexample: `Papers.arxiv_2205_04621.not_tendsto_momentRatioCoeff_paper_half`
   - Repaired convergence & $O(1)$ bound: `Papers.arxiv_2205_04621.tendsto_momentRatioCoeff_of_tendsto_ratio`,
     `Papers.arxiv_2205_04621.tendsto_momentRatioCoeff_rational`,
     `Papers.arxiv_2205_04621.momentRatioCoeff_isBigO_of_tendsto_ratio`

5. **Beta density tail ratio and log-density remainder bound** (`eq:ConstIntermStep` and
   `lem:Log_Term_bound`, `ISIT_2021_Extended_v4.tex:477, 1393, 1448, 1484`):
   The intermediate Beta tail bound omits the factor $(p(1-p))^{-\frac{1}{2}(1-1/q)}$ in front of
   $\tilde{K}_{q,n}$. Furthermore, the non-asymptotic $K_3$ upper bound requires $p + \varepsilon < 1$,
   positivity of $f$ on $F^{-1}([p - \varepsilon, p + \varepsilon])$, $\|f\|_{r+1} < \infty$, and
   separate handling of the endpoint $q = \infty, r = 1$ ($m = 2$).
   - Counterexample: `Papers.arxiv_2205_04621.not_constIntermStep_paper`
   - Repaired bounds & $K_3$ asymptotic: `Papers.arxiv_2205_04621.beta_rpow_ratio_le_repaired`,
     `Papers.arxiv_2205_04621.klGapK3_le_repaired_finite`,
     `Papers.arxiv_2205_04621.klGapK3_le_repaired_top`,
     `Papers.arxiv_2205_04621.klGapK3_isBigO_of_bounded_offset`

## Module Inventory & Source Correspondence

| Module | Paper Section / Labels | Main Lean Declarations |
|---|---|---|
| `Papers.arxiv_2205_04621.Defs` | §§I–III, Gaussian approx $G_{n,p}$, KL decomposition $K_1, K_2, K_3$, regularity | `gaussianApprox`, `entropyAuxT`, `klGapK1`, `klGapK2`, `klGapK3`, `momentRatioCoeff`, `HasRegularQuantileDensity` |
| `Papers.arxiv_2205_04621.BetaRatioTail` | App. D (`eq:ConstIntermStep`), Beta mode & tail exponential bounds | `not_constIntermStep_paper`, `beta_rpow_ratio_le_repaired`, `kl_bernoulli_ge_two_mul_sq`, `betaPDFReal_compl_Icc_le` |
| `Papers.arxiv_2205_04621.MomentBounds` | §IV-B `lem:BOund_On_Moments` (`eq:limit_of_C`), quantile & order-stat $L^q$ bounds | `abs_quantile_rpow_le_lintegral_div_min`, `integrable_abs_orderStatistic_rpow`, `not_tendsto_momentRatioCoeff_paper_half`, `tendsto_momentRatioCoeff_of_tendsto_ratio` |
| `Papers.arxiv_2205_04621.UniformEntropy` | §IV-B `lem:uniform_entropy`, `eq:approximation_of_h(u)`, $K_1 = O(1/n)$ | `diffEntropy_orderStatistic_uniformMeasure`, `not_betaDiffEntropy_paper_approx_half`, `betaDiffEntropy_shifted_asymptotic`, `klGapK1_isBigO_of_bounded_offset` |
| `Papers.arxiv_2205_04621.QuantileCalculus` | §II `eq:Mean_and_variance_Uk`, App. A `lem:UBPAC`, local $C^2$ quantile Taylor/MVT | `not_eq_Mean_and_variance_Uk_paper`, `variance_orderStatistic_uniformMeasure`, `betaMeasure_compl_Icc_le`, `quantile_taylor_second_order_bound` |
| `Papers.arxiv_2205_04621.QuantileError` | §IV-B `lem:term_T2`, `lem:termT2_1`, `cor:T2asymptotic`, $K_2 = O(1/\sqrt{n})$ | `not_lem_term_T2_paper_uniform`, `quantile_mse_le_repaired`, `quantile_mse_ge_repaired`, `klGapK2_isBigO_of_bounded_offset` |
| `Papers.arxiv_2205_04621.LogDensityTerm` | §IV-B `lem:Log_Term_bound`, App. D, $K_3 = O(1/\sqrt{n})$ | `klGapK3_le_repaired_finite`, `klGapK3_le_repaired_top`, `klGapK3_isBigO_of_bounded_offset` |
| `Papers.arxiv_2205_04621.EntropicCLT` | §IV `lem:IntStep` (`eq:IntStep`) & §III **Theorem 1 (`thm:EntroVers`)** | `klDiv_orderStatistic_eq_klGap_sum`, `klDiv_pi_orderStatistic_toReal_isBigO_of_bounded_offset`, `klDiv_iIndepFun_orderStatistic_toReal_isBigO_floor`, `nonvacuity_thm_EntroVers` |
| `Papers.arxiv_2205_04621.ExampleHeavyTail` | §IV-A Cauchy remark & **Example 1 (`eq:Den2`)** ($D(X_{(k)} \| G_{n,p}) = \infty$) | `not_integrable_abs_cauchyMeasure_zero_one`, `not_integrable_abs_rpow_heavyTailMeasure`, `klDiv_iIndepFun_orderStatistic_heavyTailMeasure_eq_top` |
| `Papers.arxiv_2205_04621.ExampleLogDensity` | §IV-A **Example 2 (`eq:Den1`)** ($f_2 \notin L^m$, $K_1 + K_2 + K_3 = \Theta(1/n)$) | `not_memLp_logDensityEx`, `hasRegularQuantileDensity_logDensityExMeasure`, `klGap_sum_logDensityEx_isTheta_rational` |
| `Papers.arxiv_2205_04621.ExampleLogDensityKL` | §IV-A **Example 2 (`eq:Den1`)** full KL divergence $D(X_{(np)} \| G_{n,p}) = \Theta(1/n)$ | `klDiv_logDensityEx_eq_klGap_sum`, `klDiv_logDensityEx_toReal_isTheta_rational`, `klDiv_iIndepFun_logDensityEx_toReal_isTheta_rational` |
| `Papers.arxiv-2205.04621` | Top-level package umbrella | Re-exports all modules in `Papers.arxiv_2205_04621` |
