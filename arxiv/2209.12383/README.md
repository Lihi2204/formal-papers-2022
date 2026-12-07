# On Robustness of Double Linear Trading with Transaction Costs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Chung-Han Hsieh**, *On Robustness of Double Linear Trading with Transaction Costs*, `arXiv:2209.12383v1` (*IEEE Control Systems Letters*, 2022; DOI: `10.1109/LCSYS.2022.3218541`).

## Source & Attribution

- **Title**: *On Robustness of Double Linear Trading with Transaction Costs*
- **Author(s)**: Chung-Han Hsieh
- **Copyright**: Copyright © 2022 Chung-Han Hsieh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.12383 (`arXiv:2209.12383v1`); DOI: https://doi.org/10.1109/LCSYS.2022.3218541; IEEE Control Systems Letters, 2022
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, recursive and closed-form account equations, remarks, lemmas, and theorems in **Sections II and III** of `arXiv:2209.12383v1`. Section IV of the source paper consists of numerical Monte-Carlo simulations (geometric Brownian motion with jumps) and an empirical historical backtest on BTC-USD prices rather than formal mathematical propositions, and Section V is a narrative conclusion.

## Formalization Notes

Three minor statement discrepancies in Section III of `IEEE_LCSS_Robust_Linear_Policy_with_Costs_submitted_ver.tex` (`arXiv:2209.12383v1`) were identified during formalization, each paired with a sharp repaired theorem and compiling Lean counterexamples under standard Lean axioms on an explicit i.i.d. bounded return process in [`Papers/arxiv_2209_12383/CounterexamplesAndWitnesses.lean`](Papers/arxiv_2209_12383/CounterexamplesAndWitnesses.lean):

1. **Variance scaling factor and cross-term sign in Lemma 3.2** (, `IEEE_LCSS_Robust_Linear_Policy_with_Costs_submitted_ver.tex:498–515`, proof lines `542–576`):
   - *Missing $V_0^2$ prefactor*: Because $\mathcal{G}_k(\alpha, w, X, \varepsilon) = V_0 (\alpha R_L(k) + (1 - \alpha) R_S(k) - 1)$, its variance scales by $V_0^2$; the proof sets $V_0 := 1$ without restoring $V_0^2$ in the statement (lines 507–513). Counterexample: `Papers.arxiv_2209_12383.erratum_variance_scaling_counterexample` ($V_0 = 2$, $\alpha = 1$, $w = 1$, $\varepsilon = 0$, $k = 1$, $X(j) \in \{-1/2, 1/2\}$: true variance is $1$, whereas the unscaled formula gives $1/4$).
   - *Sign in the cross-term base*: The one-period product $(1 + w(X(j) - \varepsilon))(1 - w(X(j) + \varepsilon))$ has expectation $1 - 2 w \varepsilon - w^2((\mu^2 + \sigma^2) - \varepsilon^2)$, whereas lines 510 and 575 write $+ 2 w \varepsilon$. Counterexample: `Papers.arxiv_2209_12383.erratum_variance_cross_term_counterexample` ($V_0 = 1$, $\alpha = 1/2$, $w = 1/2$, $\varepsilon = 1/2$, $k = 1$, $X(j) \in \{-1/2, 1/2\}$: true variance is $0$, whereas the $+2w\varepsilon$ formula gives $1/2$).
   - *Sharp repair*: Formalized in `cumGainLossVarianceFormula` and `variance_cumGainLoss_eq` (`Papers/arxiv_2209_12383/Performance.lean`).
2. **Boundary case $(\mu, \varepsilon) = (0, 0)$ in Lemma 3.4** (, `IEEE_LCSS_Robust_Linear_Policy_with_Costs_submitted_ver.tex:635–639`, proof lines `658–661`):
   - When $\mu = 0$ and $\varepsilon = 0$, $\overline{\mathcal{G}}_k(\alpha, w, 0, 0) = 0$ is identically constant in $w \in \mathcal{W}$ and hence convex rather than strictly convex (and line 659 typesets the second-derivative prefactor $k(k-1)$ as $k(k-1)^2$). Counterexample: `Papers.arxiv_2209_12383.erratum_strict_convexity_counterexample`.
   - *Sharp repair*: `expectedCumGainLossFormula_convexOn_weight` proves convexity for all $(\mu, \varepsilon)$, and `expectedCumGainLossFormula_strictConvexOn_weight` proves strict convexity whenever $(\mu, \varepsilon) \neq (0, 0)$ (`Papers/arxiv_2209_12383/ConvexityAndRPE.lean`).
3. **Asymmetry and boundary details in Remark 3.5(ii) and Remark 3.7** (`IEEE_LCSS_Robust_Linear_Policy_with_Costs_submitted_ver.tex:678–685` and `780–783`):
   - In Remark 3.5(ii), the stated nonlinear equation for the stationary point $\mu_0$ at $\alpha \neq 1/2$ (line 680) writes $e^{\frac{1}{k} \log \frac{\alpha}{1-\alpha}} = \frac{1 + w(\mu - \varepsilon)}{1 - w(\mu + \varepsilon)}$; setting the $\mu$-derivative $k w V_0 \big(\alpha (1 + w(\mu - \varepsilon))^{k-1} - (1 - \alpha)(1 - w(\mu + \varepsilon))^{k-1}\big)$ to zero instead yields $e^{\frac{1}{k-1} \log \frac{1-\alpha}{\alpha}} = \frac{1 + w(\mu_0 - \varepsilon)}{1 - w(\mu_0 + \varepsilon)}$ (`deriv_expectedCumGainLoss_mean_eq_zero_iff` and `stationaryMean` in `ConvexityAndRPE.lean`; counterexample `erratum_remark35_stationary_eq_counterexample` in `CounterexamplesAndWitnesses.lean`). Moreover, existence of two zero-crossings $\mu_\pm^* \in [X_{\min}, X_{\max}]$ with strict positivity outside $[\mu_-^*, \mu_+^*]$ holds whenever $\overline{\mathcal{G}}_k$ is positive at the endpoints $X_{\min}$ and $X_{\max}$ (proved in `exists_zero_crossings_expectedCumGainLossFormula` and `expectedCumGainLossFormula_pos_outside_roots`; in particular when $X_{\min} < \mu_-$ and $\mu_+ < X_{\max}$).
   - In Remark 3.7, as $k \to \infty$ with $\varepsilon = 0$, $\mu_+ \to 0^+$ and $\mu_- \to 0^-$, so for every $\mu \neq 0$ the positive-cost condition $\mu > \mu_+$ or $\mu < \mu_-$ holds for sufficiently large $k$ (`eventually_pos_cost_regime_of_zero_cost`); $\mu = 0$ itself satisfies $\overline{\mathcal{G}}_k(1/2, w, 0, 0) = 0$.

## Module Structure

| Source Section | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section II-A (`SECTION: Problem Formulation`) | [`Papers/arxiv_2209_12383/Defs.lean`](Papers/arxiv_2209_12383/Defs.lean) | `perPeriodReturn`, `price_succ_of_perPeriodReturn`, `memLp_two_of_ae_bounds`, `integral_mem_Icc_of_ae_bounds`, `integral_mem_Ioo_of_support_bounds` |
| Section II-B (`eq: double linear feedback`, Remark 2.2) | [`Papers/arxiv_2209_12383/Defs.lean`](Papers/arxiv_2209_12383/Defs.lean) | `wMax`, `admissibleWeightSet`, `longPolicy`, `shortPolicy`, `doubleLinearPolicy` |
| Section II-C (`eq: V_L and V_S`, Remark 2.3) | [`Papers/arxiv_2209_12383/Defs.lean`](Papers/arxiv_2209_12383/Defs.lean) | `shiftedLongReturn`, `shiftedShortReturn`, `longAccountValue`, `shortAccountValue`, `accountValue`, `longAccountValue_succ`, `shortAccountValue_nonneg_and_succ_ae`, `sls_eq_doubleLinearPolicy`, `riskFreeLongAccountStep_zero_rate` |
| Section III-A (Lemma 3.1) | [`Papers/arxiv_2209_12383/Performance.lean`](Papers/arxiv_2209_12383/Performance.lean) | `minAccountValue`, `minAccountValue_pos`, `minAccountValue_le_accountValue`, `survivability` |
| Section III-B (Lemma 3.2, Remark 3.3) | [`Papers/arxiv_2209_12383/Performance.lean`](Papers/arxiv_2209_12383/Performance.lean) | `cumGainLoss`, `expectedCumGainLoss`, `expectedCumGainLossFormula`, `cumGainLossVarianceFormula`, `cumGainLossStdFormula`, `expected_cumGainLoss_eq`, `variance_cumGainLoss_eq`, `std_cumGainLoss_eq`, `expectedCumGainLoss_and_variance_zero_weight`, `cumGainLossVarianceFormula_zero_cost_zero_var`, `expectedCumGainLossFormula_zero_mean_nonpos` |
| Section III-D (Lemma 3.8) | [`Papers/arxiv_2209_12383/Performance.lean`](Papers/arxiv_2209_12383/Performance.lean) | `cash_financing` |
| Section III-C (Lemma 3.4, Remark 3.5) | [`Papers/arxiv_2209_12383/ConvexityAndRPE.lean`](Papers/arxiv_2209_12383/ConvexityAndRPE.lean) | `expectedCumGainLossFormula_convexOn_weight`, `expectedCumGainLossFormula_strictConvexOn_weight`, `expectedCumGainLossFormula_strictConvexOn_mean`, `deriv_expectedCumGainLoss_mean_eq_zero_iff`, `stationaryMean`, `expectedCumGainLossFormula_strict_min_at_stationaryMean`, `exists_zero_crossings_expectedCumGainLossFormula`, `expectedCumGainLossFormula_pos_outside_roots` |
| Section III-C (Theorem 3.6, Remark 3.7) | [`Papers/arxiv_2209_12383/ConvexityAndRPE.lean`](Papers/arxiv_2209_12383/ConvexityAndRPE.lean) | `muPlus`, `muMinus`, `muMinus_neg_and_muPlus_pos`, `positive_expectation_zero_cost`, `positive_expectation_pos_cost`, `expectedCumGainLoss_pos_zero_cost`, `expectedCumGainLoss_pos_pos_cost`, `tendsto_muPlus_atTop`, `tendsto_muMinus_atTop`, `tendsto_muPlus_muMinus_zero_cost` |
| Counterexamples & Intended-Domain Witness | [`Papers/arxiv_2209_12383/CounterexamplesAndWitnesses.lean`](Papers/arxiv_2209_12383/CounterexamplesAndWitnesses.lean) | `fairBernoulliProductMeasure`, `twoPointReturnProcess`, `erratum_variance_scaling_counterexample`, `erratum_variance_cross_term_counterexample`, `erratum_strict_convexity_counterexample`, `erratum_remark35_stationary_eq_counterexample`, `intended_domain_joint_witness` |
| Umbrella Export | [`Papers/arxiv_2209_12383.lean`](Papers/arxiv_2209_12383/) | Re-exports `Defs`, `Performance`, `ConvexityAndRPE`, and `CounterexamplesAndWitnesses` inside `namespace Papers.arxiv_2209_12383` |
