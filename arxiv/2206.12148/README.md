# On Data-Driven Log-Optimal Portfolio: A Sliding Window Approach (`arXiv:2206.12148v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Pei-Ting Wang and Chung-Han Hsieh, *"On Data-Driven Log-Optimal Portfolio: A Sliding Window Approach"* (`arXiv:2206.12148v1`).

## Formalization Notes

None. See `## Formalization Notes`.

## Source & Attribution

- **Title**: *On Data-Driven Log-Optimal Portfolio: A Sliding Window Approach*
- **Author(s)**: Pei-Ting Wang, Chung-Han Hsieh
- **Copyright**: Copyright © 2022 Pei-Ting Wang, Chung-Han Hsieh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.12148 (`arXiv:2206.12148v1`); DOI: https://doi.org/10.1016/j.ifacol.2022.11.098; IFAC-PapersOnline, vol. 55, no. 30, pp. 474-479, 2022
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Summary

This formalization covers all mathematical formulations, concave optimization properties, sliding-window algorithms, risk and performance metrics, time-reversal bear-market symmetries, and multi-asset non-vacuity and separation benchmarks from the compiled LaTeX source (`MTNS22_freq_submitted_ver.tex`, `arXiv:2206.12148v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Mathematical theory**: Exact modeling of long-only, cash-financed unit-simplex portfolio weights, simple and riskless asset returns, return interval bounds, recursive account value dynamics, expected per-period log-growth maximization as a concave program (convexity and compactness of the simplex, concavity and continuity of the log-growth objective, existence of global maximizers, Karush–Kuhn–Tucker optimality characterization, and uniqueness under support separation), the data-driven sliding-window optimization procedure and single-asset window dominance, all performance and drawdown metrics, and horizon time-reversal symmetry.
- **Empirical studies**: The source paper's numerical tables and plots (Examples 1 and 2, Tables 1–4, Figures 1–6) solve empirical CVXPY instances on historical daily ETF price data (VT, BND, BNDX) and its time-reversed counterpart. In addition to formalizing the exact time-reversal transformation and finite-grid window-size selection over candidate sets, this formalization provides constructive, machine-checked three-asset witnesses verifying joint satisfiability of all standing hypotheses, exact alignment with the third-unit benchmark $e_3 = [0, 0, 1]^T$, and strict outperformance of the time-varying sliding-window strategy over constant-weight allocation in both bull/rotation and time-reversed bear regimes.

## Module Structure & Source Correspondence

| Source Section | Lean Module | Key Declarations (`Papers.arxiv_2206_12148`) |
|:--- |:--- |:--- |
| Umbrella Export | [`Papers/arxiv_2206_12148.lean`](Papers/arxiv_2206_12148/) | Re-exports all four paper modules |
| §2, §2.1, §2.2 (Eq. (1), Remark 2.1) | [`Formulation.lean`](Papers/arxiv_2206_12148/Formulation.lean) | `portfolioSimplex`, `stockReturn`, `risklessReturn`, `WithinReturnBounds`, `accountValue`, `periodLogReturn`, `discreteExpectedLogGrowth`, `concaveOn_discreteExpectedLogGrowth`, `exists_isMaxOn_discreteExpectedLogGrowth`, `isMaxOn_discreteExpectedLogGrowth_iff_kkt`, `eq_of_isMaxOn_discreteExpectedLogGrowth`, `constAccountValue_le_sup_timeVarying` |
| §3 (Eq. (2), Algorithm 1) | [`SlidingWindow.lean`](Papers/arxiv_2206_12148/SlidingWindow.lean) | `realizedReturn`, `slidingWindowObjective`, `concaveOn_slidingWindowObjective`, `exists_isMaxOn_slidingWindowObjective`, `slidingWindowWeight`, `isMaxOn_slidingWindowWeight`, `isMaxOn_pi_single_of_window_dom`, `slidingWindowStrategy`, `slidingWindowAccountValue`, `constAccountValue_le_slidingWindow_at_step` |
| §4.1 (Performance Metrics) | [`PerformanceMetrics.lean`](Papers/arxiv_2206_12148/PerformanceMetrics.lean) | `portfolioRealizedReturn`, `cumulativeReturn`, `realizedLogGrowth`, `realizedLogGrowth_le_cumulativeReturn`, `excessReturn`, `sampleMeanReturn`, `sampleStdReturn`, `realizedSharpeRatio`, `multiPeriodSharpeRatio`, `maxDrawdown`, `maxDrawdown_eq_runningPeak` |
| §4.2 (Examples 1–2, Fig. 4) & §5 | [`EmpiricalStudies.lean`](Papers/arxiv_2206_12148/EmpiricalStudies.lean) | `timeReversePrices`, `realizedLogGrowth_single_timeReversePrices`, `dominance_reversal_timeReversePrices`, `optimalWindowTerminalWealth`, `optimalWindowLogGrowth`, `thirdUnitPortfolio`, `exists_threeAsset_slidingWindow_outperforms_classical`, `exists_threeAsset_bearMarket_slidingWindow_witness` |
