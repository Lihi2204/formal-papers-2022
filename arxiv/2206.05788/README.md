# Identifying and estimating effects of sustained interventions under parallel trends assumptions

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the causal identification, estimation, sensitivity analysis, dynamic regime, and latent confounding results of Renson, Hudgens, Keil, Zivich, and Aiello (`arXiv:2206.05788v2`).

## Formalization Notes

Source: Audrey Renson, Michael G. Hudgens, Alexander P. Keil, Paul N. Zivich, and Allison E. Aiello, *Identifying and estimating effects of sustained interventions under parallel trends assumptions*, `arXiv:2206.05788v2` (DOI: `10.1111/biom.13862`).

None.

## Source & Attribution

- **Title**: *Identifying and estimating effects of sustained interventions under parallel trends assumptions*
- **Author(s)**: Audrey Renson, Michael Hudgens, Alexander Keil, Paul Zivich, Allison Aiello
- **Copyright**: Copyright © 2022 Audrey Renson, Michael Hudgens, Alexander Keil, Paul Zivich, Allison Aiello (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.05788 (`arXiv:2206.05788v2`); DOI: https://doi.org/10.1111/biom.13862; arXiv stat.ME (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

- **Scope**: All mathematical definitions, assumptions (Assumptions 1–9), lemmas (Lemmas 1–3), estimating equation properties, double robustness theorems, sensitivity decompositions, and Appendix A–B proofs in `arXiv:2206.05788v2` are formalized. The Monte Carlo simulation experiment tables (Section 5.2–5.3) and the empirical U.S. COVID-19 stay-at-home mortality analysis (Section 6) are numerical/empirical data studies rather than mathematical theorems; the theoretical parallel trends derivation for the simulation data-generating mechanism (Section 5.1) is formalized in `LatentConfounding.lean`.

## Module Overview

- [`Papers/arxiv_2206_05788.lean`](Papers/arxiv_2206_05788/): Top-level module re-exporting all six submodules below.
- [`Papers/arxiv_2206_05788/Defs.lean`](Papers/arxiv_2206_05788/Defs.lean): Longitudinal histories (`hist`, `histPrefix`, `histSigma`), static and dynamic treatment regimes (`DynamicRegime`, `staticRegime`, `regimeEvent`, `staticRegimeEvent`), staggered discontinuation designs (`IsStaggeredDiscontinuation`, `IsStaggeredDiscontinuationDyn`), sequential positivity (`HasSequentialPositivity`, `HasSequentialPositivityDyn`), backward iterated conditional expectations (`iterCondExp`), standard and parallel trends $g$-formula functionals (`gFormulaParam`, `ptGFormulaParam`, `ptGFormulaParamDyn`, `causalMean`), and linearity/a.e.-congruence APIs (Section 2, Section 3, Section 4, Section 7.2).
- [`Papers/arxiv_2206_05788/Identification.lean`](Papers/arxiv_2206_05788/Identification.lean): Static SUTVA (`SatisfiesSUTVA`, Assumption 1), conditional parallel trends (`SatisfiesParallelTrends`, Assumption 3), the Appendix A downward conditional expectation induction (`seqGFormulaTerm_static_step`, `seqGFormulaTerm_static_eq_integral`), Lemma 1 (`ptGFormulaParam_eq_causalMean`: $\psi_t = \mu_t$), and a finite longitudinal witness with unmeasured baseline confounding (`witness_ptGFormulaParam_eq_causalMean`, `witness_gFormulaParam_ne_causalMean`) (Section 3, Appendix A).
- [`Papers/arxiv_2206_05788/Estimators.lean`](Papers/arxiv_2206_05788/Estimators.lean): Telescoping decomposition $\psi_t = \phi_{0,0} + \sum_{k=1}^t (\phi_{k,k} - \phi_{k-1,k})$ (`ptGFormulaParam_eq_sum_gFormulaParam`), stacked estimating equation (`psiEstFn`, `stackedPsiEstFn`), consistency and asymptotic normality of stacked Z-estimators (`stacked_ptGFormula_consistent`, `stacked_ptGFormula_can`), unstabilized and stabilized IPTW identification (`cumTreatmentProb`, `stabilizedIPTW`, `ipw_gFormulaParam_eq`, `robins_lemma_1_1_stabilized_iptw`, `iptwPtGFormula_eq_ptGFormulaParam`), and iterated conditional expectation (ICE) backward regression representation and score unbiasedness (`iceIterRegression`, `gFormulaParam_eq_integral_ice`, `iceEstimatingFn`, `ice_stacked_ee_unbiased`) (Sections 4.1–4.3).
- [`Papers/arxiv_2206_05788/DoubleRobustness.lean`](Papers/arxiv_2206_05788/DoubleRobustness.lean): Efficient influence curve (`tmleEIC`), mean-zero unbiasedness under correctly specified outcome regressions (`tmleEIC_mean_zero_of_outcome_correct`) or correctly specified treatment propensities (`tmleEIC_mean_zero_of_treatment_correct`), double robustness (`tmleEIC_doubly_robust`, `tmle_ptGFormulaParam_doubly_robust`), and a concrete two-state separation witness (`tmle_double_robustness_separation`) (Section 4.4).
- [`Papers/arxiv_2206_05788/Extensions.lean`](Papers/arxiv_2206_05788/Extensions.lean): Sensitivity analysis for violations of parallel trends (`ptViolationBias`, `ptSensitivityParam`, `shiftedGFormulaParam`, `ptSensitivityParam_eq_causalMean`, `ptSensitivityParam_zero_eq_ptGFormulaParam`, `ptSensitivityParam_eq_sum_shiftedGFormulaParam`) and dynamic treatment regime identification (`SatisfiesSUTVADyn`, Assumption 4; `SatisfiesParallelTrendsDyn`, Assumption 6; Lemma 2 `ptGFormulaParamDyn_eq_causalMeanDyn`: $\psi_t^g = \mu_t^g$) (Section 7.1, Section 7.2).
- [`Papers/arxiv_2206_05788/LatentConfounding.lean`](Papers/arxiv_2206_05788/LatentConfounding.lean): Additive equi-confounding (`SatisfiesAdditiveEquiConfounding`, Assumption 7), latent sequential ignorability (`SatisfiesLatentIgnorability`, Assumption 8), conditional independence of measured covariates from the unmeasured baseline confounder (`SatisfiesCovariateIndepUnmeasured`, Assumption 9), Lemma 3 (`satisfiesParallelTrends_of_latentConfounding`), Section 5.1 linear unmeasured confounding corollaries (`satisfiesParallelTrends_of_linear_unmeasured_confounding`, `ptGFormulaParam_eq_causalMean_of_linear_unmeasured_confounding`), and a joint non-vacuity witness (`latentWitness_assumptions`) (Section 5.1, Appendix B).
