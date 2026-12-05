# Tight relative estimation in the mean of Bernoulli random variables

Lean 4 formalization of Mark Huber, *Tight relative estimation in the mean of Bernoulli random variables* (`arXiv:2210.12861v1`).

## Source & Attribution

- **Title**: *Tight relative estimation in the mean of Bernoulli random variables*
- **Author(s)**: Mark Huber
- **Copyright**: Copyright © 2022 Mark Huber (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.12861 (`arXiv:2210.12861v1`); arXiv cs.LG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Three minor formula and monotonicity discrepancies in the compiled LaTeX source of Mark Huber, *Tight relative estimation in the mean of Bernoulli random variables* (`arXiv:2210.12861v1`), are accompanied by compiling counterexamples in `Papers/arxiv-2210.12861/Errata.lean` and sharp repairs formalized in `TwoStageDKLR.lean` and `ShiftedGridUnbiased.lean`:

1. **Stage-1 lower confidence bound in `two_stage_dklr` (`arXiv_combined_2022-10-23.tex:364`, `arXiv:2210.12861v1`, §2, Step 1)**: Step 1 runs `GBAS` with parameters $(\sqrt{\epsilon}, \delta / 2)$ to obtain $\hat{p}_1$ satisfying $\mathbb{P}(|\hat{p}_1 / p - 1| > \sqrt{\epsilon}) \le \delta / 2$, and writes $a = \hat{p}_1 / (1 + \epsilon)$ while stating $\mathbb{P}(p < a) \le \delta / 2$. Because $\hat{p}_1$ has relative error tolerance $\sqrt{\epsilon}$ rather than $\epsilon$, $\{|\hat{p}_1 / p - 1| \le \sqrt{\epsilon}\}$ guarantees only $p \ge \hat{p}_1 / (1 + \sqrt{\epsilon}) < \hat{p}_1 / (1 + \epsilon)$ for $\epsilon \in (0, 1)$ (consistent with §2.2 at `arXiv_combined_2022-10-23.tex:408` and Appendix A.1 at `arXiv_combined_2022-10-23.tex:670`, which both divide by $1 + \sqrt{\epsilon}$). Counterexamples: `Papers.arxiv_2210_12861.counterexample_twoStage_step1_lower_bound` (Dirac witness for every $\epsilon, \delta \in (0, 1)$) and `Papers.arxiv_2210_12861.counterexample_twoStage_step1_lower_bound_gbas` (actual `GBAS` estimator at $\epsilon = 81/100$, $\delta = 1/5$, $k_1 = 2$). Sharp repair: `twoStageLowerBound` defines $a = \hat{p}_1 / (1 + \sqrt{\epsilon})$, yielding Theorem 2.2 (`Papers.arxiv_2210_12861.twoStageDklr_isRas`, `Papers.arxiv_2210_12861.twoStageDklr_gbas_isRas`).
2. **Non-antitonicity of `find_k` tail-error bound in $k$ (`arXiv_combined_2022-10-23.tex:348`, `arXiv_combined_2022-10-23.tex:368`, `arXiv:2210.12861v1`, §2)**: The text partitions $[a, b]$ into subintervals, computes the smallest $k$ for each subinterval via `find_k`, and states that taking the maximum of those $k$ values works for every subinterval individually. Because $(k - 1)/((1 \pm \epsilon)p)$ crosses integer points of $\mathrm{NegBin}(k, p)$ non-monotonically, `findKError ε a b k` is not antitone in $k$. Counterexample: `Papers.arxiv_2210_12861.counterexample_findKError_not_antitone` at $\epsilon = 1/10$, $\delta = 4/5$, $[a, b] = [1/2, 13/25]$, where `findK` returns $k = 2$ (`findKError = 3/4 ≤ 4/5`) while at $k = 3$ `findKError = 207027/250000 > 4/5`. Sharp repair: `twoStageSampleSize` selects the smallest $k \ge 2$ simultaneously satisfying `findKError ≤ δ / 2` across all partition subintervals (`exists_twoStageSampleSize`, `twoStageSampleSize_spec`), and `twoStagePartitionSteps` chooses subinterval widths $\le \min(\epsilon(1-a)/10, \epsilon a / 2)$ so $a_{i+1} < (1 + \epsilon)a_i$ holds for all $a \in (0, 1)$.
3. **Marginal law and individual unbiasedness of shifted-grid coordinates (`arXiv_combined_2022-10-23.tex:451`–`470`, `arXiv:2210.12861v1`, §3, eq. (21))**: For $n \ge 1$ and $U \sim \mathrm{Unif}([0, 1])$, the text states that each individual coordinate $U_i = ((i - 1 + U)/n) \bmod 1$ is $\mathrm{Unif}([0, 1])$ and each individual $\hat{p}_i = (k - 1)/F_{[G \mid M]}^{-1}(U_i)$ is unbiased for $p$. In fact, $U_i \sim \mathrm{Unif}([(i-1)/n, i/n])$ (stratified sampling). Counterexamples (`n = 2`): `Papers.arxiv_2210_12861.counterexample_shiftedGridPoint_not_uniform` ($\mathbb{P}(U_0 \le 1/2) = 1 \ne 1/2$), `Papers.arxiv_2210_12861.counterexample_shiftedGridPoint_individual_biased` (conditional expectation strictly exceeds $(k - 1)/(M - 1) = 1$ at $k = 2, M = 2$), and `Papers.arxiv_2210_12861.counterexample_shiftedGridPoint_unconditional_biased` (unconditional expectation over $M \sim \mathrm{NegBin}(2, p)$ strictly exceeds $p$ for every $p \in (0, 1]$). Sharp repair: `hasLaw_shiftedGridPoint` and `integral_shiftedGrid_average` establish the stratified laws and exact average identity, so the sample average $\hat{p}_{\mathrm{unb}}$ is strictly unbiased (`Papers.arxiv_2210_12861.unbiased_shiftedGridUnbiasedEstimator`, `Papers.arxiv_2210_12861.integral_shiftedGridUnbiasedEstimator_eq`).

## Overview & Scope

All definitions, intermediate lemmas, main theorems, asymptotic expansions, and discrepancy repairs in Sections 1–3 of `arXiv:2210.12861v1` are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Section 1 (Introduction, `DKLR`, and `GBAS`)**:
   - The $(\epsilon, \delta)$-randomized approximation scheme (`ras`) criterion (`IsRas`), 1-based geometric and negative binomial laws (`shiftedGeoMeasure`, `shiftedNegBinMeasure`), and the `DKLR` / `GBAS` estimators.
   - **Theorem 1.1** (`hasLaw_geometricSum_expMeasure`): if $G \sim \mathrm{Geo}(p)$ and $A_1, A_2, \ldots$ are independent $\mathrm{Exp}(1)$ random variables independent of $G$, then $\sum_{i=1}^G A_i \sim \mathrm{Exp}(p)$.
   - Exact unbiasedness of $\hat{p}_{\mathrm{GBAS}} = (k - 1)/M$ for $k \ge 2$ (`integral_gbasEstimator_eq`), scale-free distribution $p / \hat{p}_{\mathrm{GBAS}} \sim \mathrm{Gamma}(k, k - 1)$ (`hasLaw_gbasRatio_gammaMeasure`), $(\epsilon, \delta)$-ras guarantee (`gbas_isRas`), and finite sample complexity bound (`exists_gbasSampleSize`).

2. **Section 2 (The two-stage algorithm, tilting, and running time)**:
   - Shared uniform sequence coupling $T_k(p) = \inf\{t : \sum_{i=1}^t \mathbf{1}(U_i < p) \ge k\}$, pointwise monotonicity $T_k(p') \le T_k(p)$ for $p \le p'$ (`uniformHittingTime_anti_p`), and distributional identification $T_k(p) \sim \mathrm{NegBin}(k, p)$ (`hasLaw_uniformHittingTime_shiftedNegBin`).
   - **Theorem 2.1** (`shiftedNegBin_stochastic_order`): stochastic dominance $\mathbb{P}(T_k(p) \le a) \le \mathbb{P}(T_k(p') \le a)$ for $0 < p \le p' \le 1$.
   - Upper and lower tail bounds for `DKLR` over $[p_1, p_2]$ (`dklr_upper_tail_bound`, `dklr_lower_tail_bound`), single-interval and subinterval-partition `find_k` guarantees (`dklr_interval_isRas`, `dklr_partition_isRas`), and **Theorem 2.2** (`twoStageDklr_isRas`) establishing the $(\epsilon, \delta)$-ras property for `two_stage_dklr` using the sharp Stage-1 lower bound $a = \hat{p}_1 / (1 + \sqrt{\epsilon})$.
   - Tail-balancing tilt factor $c_{\mathrm{tilt}}(\epsilon) > 1$ (`tiltFactor_gt_one`), fourth-order expansion $c_{\mathrm{tilt}}(\epsilon) = 1 + \frac{2}{3}\epsilon^2 + O(\epsilon^4)$ (`tiltFactor_sub_quadratic_le`), and optimal speedup limit $\lim_{(\epsilon, \delta) \to (0^+, 0^+)} \rho(p, \epsilon, \delta) = (1 - p)^{-1}$ (`tendsto_speedupEstimate`).

3. **Section 3 (Shifted-grid unbiased estimator)**:
   - Stratified subinterval laws $U_i = ((i + U)/n) \bmod 1 \sim \mathrm{Unif}([i/n, (i+1)/n])$ (`hasLaw_shiftedGridPoint`) and exact stratified integration identity $\mathbb{E}[\frac{1}{n}\sum_{i=0}^{n-1} g(U_i)] = \mathbb{E}[g(U)]$ (`integral_shiftedGrid_average`).
   - Gamma–Negative Binomial hierarchical mixture $\sum_{m} \mathbb{P}(M = m)\,\mathrm{Gamma}(m, 1) = \mathrm{Gamma}(k, p)$ (`gamma_negBin_mixture_eq`), inverse transform sampling via `TauCeti.inverseRegularizedGamma` (`hasLaw_inverseRegularizedGamma_uniform`), conditional expectation $\mathbb{E}[\hat{p}_{\mathrm{unb}} \mid M] = (k - 1)/(M - 1)$ (`integral_shiftedGridUnbiasedEstimator_given_M`), and exact unconditional unbiasedness $\mathbb{E}[\hat{p}_{\mathrm{unb}}] = p$ (`unbiased_shiftedGridUnbiasedEstimator`).
   - Exact ratio formula $r = \hat{p}_{\mathrm{unb}} / \hat{p}_{\mathrm{b}}$ (`shiftedGridUnbiasedEstimator_div_gbasEstimator`), strict anti-monotonicity in $U \in (0, 1)$ (`strictAntiOn_unbiasedToBiasedRatio`), and the $1 - \delta_1$ quantile concentration bound (`prob_unbiasedToBiasedRatio_rel_error_le`) underlying Table 2.

*(Appendix A of `arXiv:2210.12861v1` consists of R scripts generating numerical summary tables; the analytical formulas and bounds underlying those scripts are formalized in `TwoStageDKLR.lean`, `TiltingSpeedup.lean`, and `ShiftedGridUnbiased.lean`.)*

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv-2210.12861.lean` | Top-level export aggregating all submodules |
| `Papers/arxiv-2210.12861/Defs.lean` | Core definitions, shifted discrete distributions, hitting times, estimators, tilt factor, and shifted grid |
| `Papers/arxiv-2210.12861/GeoExpGamma.lean` | Theorem 1.1 (geometric sum of exponentials) and `GBAS` unbiasedness, scale-freeness, and sample complexity |
| `Papers/arxiv-2210.12861/GammaMixture.lean` | Gamma–Negative Binomial hierarchical mixture and inverse transform sampling |
| `Papers/arxiv-2210.12861/StochasticOrder.lean` | Uniform coupling, hitting-time distribution, Theorem 2.1 (stochastic dominance), and `DKLR` tail bounds |
| `Papers/arxiv-2210.12861/TwoStageDKLR.lean` | `find_k` termination, Stage-2 grid partition, measurability of `K(a)`, and Theorem 2.2 (`two_stage_dklr`) |
| `Papers/arxiv-2210.12861/TiltingSpeedup.lean` | Tail-balancing tilt factor fourth-order asymptotic expansion and optimal speedup limit |
| `Papers/arxiv-2210.12861/ShiftedGridUnbiased.lean` | Stratified shifted-grid integration, conditional and unconditional unbiasedness of $\hat{p}_{\mathrm{unb}}$, and ratio concentration |
| `Papers/arxiv-2210.12861/Errata.lean` | Compiling counterexamples for three minor formula and monotonicity slips in `arXiv:2210.12861v1` |
