# The E-Bayesian Estimation and its E-MSE of Lomax distribution under different loss functions (`arXiv:2209.05356v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical results in Kaiwei Liu and Yuxuan Zhang, *"The E-Bayesian Estimation and its E-MSE of Lomax distribution under different loss functions"* (`arXiv:2209.05356v1`).

## Formalization Notes

The following discrepancies were identified when formalizing Kaiwei Liu and Yuxuan Zhang, *"The E-Bayesian Estimation and its E-MSE of Lomax distribution under different loss functions"* (`EBLS.tex`, `arXiv:2209.05356v1`):

1. **Lower bound on $c$ in Equation (6.5) (`EBLS.tex:670–673`)**:
   In Subsection 6.2, for the 21-observation semiconductor minority electron mobility dataset ($n = 21$, $\lambda = 3$, $T = \sum_{i=1}^{21} \ln(1 + x_i / 3) \approx 8.26969$), Equation (6.5) states that for all $c > 0.25$,
   $$\hat{\alpha}_{ML} > \hat{\alpha}_{EB1} > \hat{\alpha}_{EB2} > \hat{\alpha}_{EB3}.$$
   While $\hat{\alpha}_{EB1} > \hat{\alpha}_{EB2} > \hat{\alpha}_{EB3}$ holds universally for all $c > 0$ (`eBayesEstEL_lt_eBayesEstKL`, `eBayesEstKL_lt_eBayesEstSEL`), the strict inequality $\hat{\alpha}_{ML} > \hat{\alpha}_{EB1}$ fails near $c = 0.25$ (indeed Table 7 at $c = 0.25$ reports $\hat{\alpha}_{EB1} \approx 2.56133 > 2.539392 \approx \hat{\alpha}_{ML}$, and the crossover occurs near $c \approx 0.391$).
   - **Formalized counterexample**: `Papers.arxiv_2209_05356.realData21_eBayesEstSEL_gt_mle_at_three_tenths` proves $\hat{\alpha}_{ML} < \hat{\alpha}_{EB1}$ at $c = 3/10 > 1/4$ on `realData21` with $\lambda = 3$.
   - **Formalization**: `Papers.arxiv_2209_05356.realData21_mle_gt_eBayesEstSEL` proves $\hat{\alpha}_{ML} > \hat{\alpha}_{EB1}$ for all $c \ge 1/2$.

2. **Duplicated symbol in Equation (6.6) (`EBLS.tex:676`)**:
   Equation (6.6) prints `\hat{\alpha}_{EB1} > \hat{\alpha}_{EB2} > \hat{\alpha}_{EB2} > \hat{\alpha}_{EB3}` with `\hat{\alpha}_{EB2}` repeated; the intended and proved chain is $\hat{\alpha}_{EB1} > \hat{\alpha}_{EB2} > \hat{\alpha}_{EB3}$.

3. **Typographical subscript slips in Equations (2.4), (2.5), and Subsection 4.3 (`EBLS.tex:213, 225, 393, 398`)**:
   Equations (2.4) and (2.5) print `\hat{\alpha}_{B1}` on the left-hand side instead of `\hat{\alpha}_{B2}` and `\hat{\alpha}_{B3}` (defined in Section 2, items 2 and 3), and Subsection 4.3 prints `E-MSE(\hat{\alpha}_{EB1})` and `E-MSE(\hat{\alpha}_{EB2})` before resolving to `E-MSE(\hat{\alpha}_{EB3})` in Equation (4.12).

## Source & Attribution

- **Title**: *The E-Bayesian Estimation and its E-MSE of Lomax distribution under different loss functions*
- **Author(s)**: Kaiwei Liu, Yuxuan Zhang
- **Copyright**: Copyright © 2022 Kaiwei Liu, Yuxuan Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.05356 (`arXiv:2209.05356v1`); arXiv stat.ME (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, identities, Bayes-risk optimality theorems, closed-form E-Bayesian estimators, expected mean squared error (E-MSE) formulas, strict ordering inequalities, hyperparameter monotonicity results, and real-dataset comparisons in `arXiv:2209.05356v1` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Numerical tables from the Monte Carlo simulation study (Tables 1–6) and empirical Kolmogorov–Smirnov p-value summaries are empirical simulation/statistical outputs rather than analytical theorems.

## Module Map

- `Papers/arxiv_2209_05356.lean` — Root module re-exporting all submodules under `namespace Papers.arxiv_2209_05356`.
- `Papers/arxiv_2209_05356/Lomax.lean` — Lomax PDF, CDF, reliability function, hazard rate function, inverse CDF, canonical probability measure constructed by shifting `TauCeti.Probability.paretoMeasure`, expectation, variance, likelihood factorization, score derivative, and global maximum likelihood optimality (Section 1, Eq. 5.1).
- `Papers/arxiv_2209_05356/BayesianEstimation.lean` — Squared error loss (SEL), K-loss (KL), and entropy loss (EL) functions, general Bayes-risk minimizer characterizations, conjugate Gamma posterior density identity, closed-form Bayes estimators, and decreasing Gamma prior density derivative for $0 < a < 1$ (Section 2, Eq. 3.1).
- `Papers/arxiv_2209_05356/EBayesianEstimation.lean` — Product-measure E-Bayesian expectation operator over $Q = (0, 1) \times (0, c)$, Fubini reduction to iterated interval integrals, closed-form E-Bayesian estimators $\hat{\alpha}_{EB1}, \hat{\alpha}_{EB2}, \hat{\alpha}_{EB3}$, posterior MSEs, and closed-form E-MSE formulas (Sections 3–4).
- `Papers/arxiv_2209_05356/ComparisonAndRealData.lean` — Universal strict ordering inequalities $\hat{\alpha}_{EB3} < \hat{\alpha}_{EB2} < \hat{\alpha}_{EB1}$ and $\mathrm{E\text{-}MSE}(\hat{\alpha}_{EB1}) < \mathrm{E\text{-}MSE}(\hat{\alpha}_{EB2}) < \mathrm{E\text{-}MSE}(\hat{\alpha}_{EB3})$, strict antitonicity in $c > 0$, Padé logarithmic bounds, and real-dataset verification and boundary analysis on the 21-point semiconductor electron mobility dataset (Sections 5–7).
- `## Formalization Notes` — Formalization notes and verified source discrepancies in `arXiv:2209.05356v1`.
