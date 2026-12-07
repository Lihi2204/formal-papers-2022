# Formalization of `arXiv:2206.06421v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of:

- **Title**: *Repro Samples Method for Finite- and Large-Sample Inferences*
- **Author(s)**: Min-ge Xie, Peng Wang
- **Source**: [arXiv:2206.06421v1](https://arxiv.org/abs/2206.06421) (`stat.ME`, 2022)

All definitions, lemmas, propositions, theorems, corollaries, examples, and counterexamples are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2206_06421` and exported from [Papers/arxiv_2206_06421.lean](Papers/arxiv_2206_06421/).

Ten statement discrepancies and intermediate proof slips in the compiled LaTeX source (`ReproArchiveJune2022.tex`, `Appendix_Poof_S3.tex`, `Appendix_proofs_mixture.tex`) are documented with machine-checked counterexamples and sharp repairs in [Formalization Notes](#formalization-notes).

---

## Source & Attribution

- **Title**: *Repro Samples Method for Finite- and Large-Sample Inferences*
- **Author(s)**: Min-ge Xie, Peng Wang
- **Copyright**: Copyright © 2022 Min-ge Xie, Peng Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.06421 (`arXiv:2206.06421v1`); arXiv stat.ME (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Module Map

- [Papers/arxiv_2206_06421.lean](Papers/arxiv_2206_06421/) — Umbrella module re-exporting all eight formalization submodules.
- [Defs.lean](Papers/arxiv_2206_06421/Defs.lean) — Core repro samples framework (Section 2): `basicReproConfidenceSet`, `reproConfidenceSet`, `theorem1_exact_coverage`, `isConfidenceRegion_reproConfidenceSet`, `theorem1_approx_coverage`, `reproMinLevel`, `reproPValue`, `corollary1_reproPValue_size_le`, `genReproConfidenceSet`, `theorem2_exact_coverage`, `theorem2_approx_coverage`; Binomial Example 1 (`binomialGen`, `IsShortestBinomialInterval`, `exists_isShortestBinomialInterval`, `reproConfidenceSet_binomialGen_eq`, `hasLaw_binomialGen_pi_uniform`, `measureReal_mem_binomial_reproConfidenceSet_ge`); Nonparametric quantile Example 2(A) (`quantileEq`, `genReproConfidenceSet_quantileEq_eq_Ico_orderStatistic`, `measureReal_mem_quantile_orderStatistic_Ico_ge`).
- [TestDuality.lean](Papers/arxiv_2206_06421/TestDuality.lean) — Hypothesis test duality and optimality (Section 3.1): `testStatNuclearMap`, `classicalTestConfidenceSet`, `feasibleParamSet`, `reproConfidenceSet_testStatNuclearMap_eq_inter`, `lemma1_subset`, `lemma1_eq_iff`, `lemma1_eq_of_subset`; uniform location Example 3 (`uniformLocationGen`, `example3_strict_subset_witness`); UMA and UMA-unbiased optimality (`IsLevelAlphaConfidenceSet`, `isLevelAlphaConfidenceSet_iff_isConfidenceRegion`, `IsUMAConfidenceSet`, `IsUnbiasedConfidenceSet`, `IsUMAUnbiasedConfidenceSet`, `IsUMAConfidenceRegion`, `corollary2a_isUMAConfidenceSet_reproConfidenceSet`, `corollary2b_isUMAUnbiasedConfidenceSet_reproConfidenceSet`); pivot and likelihood ratio tests (`pivotReproConfidenceSet_coverage`, `approxPivotReproConfidenceSet_coverage`, `lrtStatistic`, `classicalLRTChiSqConfidenceSet`, `reproLRTChiSqConfidenceSet`, `reproLRTChiSqConfidenceSet_approx_coverage`); uniform extreme order statistics Example 4(b) (`extremeOrderStatMap`, `extremeOrderStatPoly`, `strictMonoOn_extremeOrderStatPoly`, `existsUnique_extremeOrderStat_cutoff`, `exists_extremeOrderStat_cutoff_iff`, `extremeOrderStat_cutoff_n5_and_n20_95`, `measureReal_mem_extremeOrderStat_reproInterval_ge`).
- [NuisanceCandidate.lean](Papers/arxiv_2206_06421/NuisanceCandidate.lean) — Nuisance parameter profiling and data-driven candidate sets (Sections 3.2–3.3, Appendix I-A/B): `profileNu`, `profileNuclearMap`, `nuisanceConfidenceSet`, `nuisanceConfidenceSet_eq_fst_image_reproConfidenceSet`, `lemma2_profileNuclearMap_coverage`, `theorem3_nuisanceConfidenceSet_coverage`; empirical depth (`empiricalDepthCdf`, `empiricalDepthRegion`, `lemma3_printed_formula_counterexample`, `lemma3_profileNu_empiricalDepth_eq`); candidate sets and screening (`candidateReproConfidenceSet`, `corollary3_candidate_coverage_sub`, `corollary3_candidate_approx_coverage`, `profileLoss`, `lossCandidateSet`, `selectorCandidateSet`, `IsLossMinimizerSelector`, `ConditionN1`, `UnconditionalConditionN1`, `IsLittleOInProbability`, `isLittleOInProbability_iff_tendstoRelInProbability`, `jensen_reverse_miss_prob_ge`, `lemma4_candidate_miss_prob_le`, `lemma4_selector_miss_prob_le`, `theorem4_markov_tail_le`, `theorem4_candidate_coverage_inProbability`, `theorem4_candidate_coverage_tendstoRelInProbability`, `lemma4_printed_unconditionalN1_counterexample`).
- [MixtureBasic.lean](Papers/arxiv_2206_06421/MixtureBasic.lean) — Normal mixture discrete-partition carrier and orthogonal projections (Section 4.1): `MembershipAssignment` (`MA(n, τ)`), `clusterSet`, `membershipMatrix`, `transpose_mul_membershipMatrix`, `expandClusterVec`, `clusterSpan`, `clusterSpan_eq_range_toEuclideanLin`, `mixtureDataVec`, `mixtureNoiseVec`, `norm_mixtureNoiseVec_bounds`, `hatProj`, `residProj`, `norm_sq_eq_hatProj_add_residProj`.
- [MixtureGeometry.lean](Papers/arxiv_2206_06421/MixtureGeometry.lean) — Spherical angular concentration and rank-one projection geometry (Appendix I-C, Lemmas 7–9): `sqCos`, `signedCos`, `subspaceSqCos`, `residNormRatio`, `perturbedThreshold`, `rankOneBeats`; counterexamples and repaired heteroscedastic bounds for Lemmas 7, 8, and 9 (`lemma7_printed_unsquared_counterexample`, `lemma7_subspaceSqCos_gt`, `lemma7_sqCos_gt`, `lemma7_indepFun`, `lemma8_printed_counterexample`, `lemma8_heteroscedastic_cos_counterexample`, `lemma8_subspaceSqCos_perturbation`, `lemma9_beta_step_counterexample`, `lemma9_rankOne_candidate_miss_bound`).
- [MixtureInference.lean](Papers/arxiv_2206_06421/MixtureInference.lean) — Normal mixture identifiability, Basu decomposition, exact conditional coverage, and Monte-Carlo consistency (Sections 4.1–4.2, Lemma 5, Theorem 5, Corollary 4, Lemma 6): `IsMinimalMixtureParam`, `isMinimalMixtureParam_iff_injective`, `mixtureA`, `mixtureB`, `mixtureC`, `mixtureReconstruct`, `indepFun_mixtureAB_mixtureC`, `condTauProb`, `mixtureTailF`, `lemma5_mixtureTailF_free_of_mu_sigma`, `lemma_Y_s_mixture`, `mixtureBorelSet`, `theorem_T_a_mixture_cond_ge`, `theorem_T_a_mixture_ge`, `MixtureNuisance`, `mixtureProfileSet`, `mixtureConfidenceSet`, `corollary4_mixtureConfidenceSet_eq`, `corollary4_mixtureConfidenceSet_coverage`, `mcCondTauProb_tendsto_ae`, `mcMixtureTailF_tendsto_ae`, `mixtureInference_fin_four_witness`.
- [MixtureCandidate.lean](Papers/arxiv_2206_06421/MixtureCandidate.lean) — Modified-BIC candidate screening and finite-/large-sample guarantees (Section 4.3 & Appendix I-C, Lemma 9, Lemma 10, Theorem 6): `MixtureDiscreteParam`, `mixtureClusterRSS`, `modifiedBICObj`, `mixtureCandidateSet`, `mixtureScreenedConfidenceSet`, `mixturePenaltyInterval`, `mixtureSeparationMin`, `pos_mixtureSeparationMin_of_injective`, `ae_pos_mixtureClusterRSS_of_minClusterCard_ge_three`, `theorem6_unguarded_singleton_counterexample`, `lemma9_mixture_candidate_miss_bound`, `lemma10_printed_rho_counterexample`, `lemma10_mixture_candidate_miss_bound`, `condMixCandProb`, `condMixScreenedCov`, `theorem6_mixture_screened_coverage_inProbability`, `theorem6_mixture_screened_coverage_tendstoRelInProbability`, `mixture_intended_domain_witness`.
- [RemarkExamples.lean](Papers/arxiv_2206_06421/RemarkExamples.lean) — Bernoulli indicator Remark 2.1, Powell's censored quantile regression Example 2(B), and generalized nuisance profiling `ex:crq_b` (Sections 2.1, 2.3, 3.2): `bernoulliIndicatorGen`, `remark21PrintedBox`, `remark21RepairedBox`, `remark21_printed_counterexample`, `remark21_reproConfidenceSet_eq`, `remark21_reproConfidenceSet_coverage`, `cqrEstimatingEq`, `cqrGramMatrix`, `cqrNuclearMap`, `cqrQuantileParam`, `cqr_powell_le_iff`, `cqrEstimatingEq_eq_zero_of_powell`, `measureReal_mem_cqr_quantileCoupled_ge`, `measureReal_mem_cqr_empiricalDepth_ge`, `genProfileNuclearMap`, `genNuisanceConfidenceSet`, `lemma3_genProfile_empiricalDepth_eq`, `theorem3_genNuisanceConfidenceSet_coverage`, `cqrCoordConfidenceSet`, `cqrCoordConfidenceSet_coverage`, `cqr_example2B_and_ex_crq_b_witness`.

---

## Source Correspondence

| Paper Reference | Formalized Declaration(s) | Module |
|---|---|---|
| Section 2.1, Eq. (1)–(3) (`B_α`, `Γ_α`) | `basicReproConfidenceSet`, `reproConfidenceSet` | `Defs.lean` |
| Section 2.1, Theorem 1 (`thm:1`) | `theorem1_exact_coverage`, `isConfidenceRegion_reproConfidenceSet`, `theorem1_approx_coverage` | `Defs.lean` |
| Section 2.1, Remark 2.1 | `remark21_printed_counterexample`, `remark21_reproConfidenceSet_eq`, `remark21_reproConfidenceSet_coverage` | `RemarkExamples.lean` |
| Section 2.1, Example 1 (Binomial) | `binomialGen`, `IsShortestBinomialInterval`, `reproConfidenceSet_binomialGen_eq`, `measureReal_mem_binomial_reproConfidenceSet_ge` | `Defs.lean` |
| Section 2.2, Corollary 1 (p-values) | `reproMinLevel`, `reproPValue`, `corollary1_reproPValue_size_le[_ae]` | `Defs.lean` |
| Section 2.3, Eq. (6) & Theorem 2 | `genReproConfidenceSet`, `theorem2_exact_coverage`, `theorem2_approx_coverage` | `Defs.lean` |
| Section 2.3, Example 2(A) (Quantiles) | `quantileEq`, `genReproConfidenceSet_quantileEq_eq_Ico_orderStatistic`, `measureReal_mem_quantile_orderStatistic_Ico_ge` | `Defs.lean` |
| Section 2.3, Example 2(B) (Powell CQR) | `cqrEstimatingEq`, `cqrNuclearMap`, `cqr_powell_le_iff`, `measureReal_mem_cqr_quantileCoupled_ge`, `measureReal_mem_cqr_empiricalDepth_ge` | `RemarkExamples.lean` |
| Section 3.1, Lemma 1 (`Lemma:1`) | `testStatNuclearMap`, `classicalTestConfidenceSet`, `reproConfidenceSet_testStatNuclearMap_eq_inter`, `lemma1_subset`, `lemma1_eq_iff` | `TestDuality.lean` |
| Section 3.1, Example 3 | `uniformLocationGen`, `feasibleParamSet_uniformLocationGen_eq`, `example3_strict_subset_witness` | `TestDuality.lean` |
| Section 3.1, Corollary 2(a)–(b) (`cor:UMA`) | `corollary2a_isUMAConfidenceSet_reproConfidenceSet`, `corollary2b_isUMAUnbiasedConfidenceSet_reproConfidenceSet` | `TestDuality.lean` |
| Section 3.1, Pivots & LRT | `pivotReproConfidenceSet_coverage`, `approxPivotReproConfidenceSet_coverage`, `reproLRTChiSqConfidenceSet_approx_coverage` | `TestDuality.lean` |
| Section 3.1, Example 4(b) | `extremeOrderStatMap`, `extremeOrderStatPoly`, `exists_extremeOrderStat_cutoff_iff`, `extremeOrderStat_cutoff_n5_and_n20_95`, `measureReal_mem_extremeOrderStat_reproInterval_ge` | `TestDuality.lean` |
| Section 3.2, Lemma 2 & Theorem 3 (`the:nuisance`) | `profileNu`, `profileNuclearMap`, `nuisanceConfidenceSet`, `lemma2_profileNuclearMap_coverage`, `theorem3_nuisanceConfidenceSet_coverage` | `NuisanceCandidate.lean` |
| Section 3.2, Lemma 3 (`lem:nuisance_depth`) | `empiricalDepthCdf`, `empiricalDepthRegion`, `lemma3_printed_formula_counterexample`, `lemma3_profileNu_empiricalDepth_eq` | `NuisanceCandidate.lean` |
| Section 3.2, `ex:crq_b` | `genProfileNuclearMap`, `genNuisanceConfidenceSet`, `lemma3_genProfile_empiricalDepth_eq`, `cqrCoordConfidenceSet_coverage`, `cqr_example2B_and_ex_crq_b_witness` | `RemarkExamples.lean` |
| Section 3.3, Corollary 3 (`cor:cand_cs_coverage`) | `candidateReproConfidenceSet`, `corollary3_candidate_coverage_sub[_ae]`, `corollary3_candidate_approx_coverage` | `NuisanceCandidate.lean` |
| Section 3.3, Condition (N1), Lemma 4 & Theorem 4 | `ConditionN1`, `jensen_reverse_miss_prob_ge`, `lemma4_candidate_miss_prob_le`, `lemma4_selector_miss_prob_le`, `theorem4_candidate_coverage_inProbability`, `theorem4_candidate_coverage_tendstoRelInProbability`, `lemma4_printed_unconditionalN1_counterexample` | `NuisanceCandidate.lean` |
| Section 4.1, Mixture Model & Minimal Params | `MembershipAssignment`, `clusterSpan`, `mixtureDataVec`, `IsMinimalMixtureParam`, `isMinimalMixtureParam_iff_injective` | `MixtureBasic.lean`, `MixtureInference.lean` |
| Section 4.2, Sufficient/Ancillary Decomposition | `mixtureA`, `mixtureB`, `mixtureC`, `mixtureReconstruct_mixtureABC`, `indepFun_mixtureAB_mixtureC` | `MixtureInference.lean` |
| Section 4.2, Lemma 5 (`lem:F_tau_M`) & Lemma 6 (`lemma:Y_s_mixture`) | `lemma5_mixtureTailF_free_of_mu_sigma`, `lemma_Y_s_mixture` | `MixtureInference.lean` |
| Section 4.2, Theorem 5 (`the:T_a_mixture`) & Corollary 4 (`cor:mix4`) | `mixtureBorelSet`, `theorem_T_a_mixture_cond_ge`, `theorem_T_a_mixture_ge`, `corollary4_mixtureConfidenceSet_eq`, `corollary4_mixtureConfidenceSet_coverage` | `MixtureInference.lean` |
| Section 4.2, MC Consistency | `mcCondTauProb_tendsto_ae`, `mcMixtureTailF_tendsto_ae` | `MixtureInference.lean` |
| Appendix I-C, Lemma 7 (`lem::angle`) | `lemma7_printed_unsquared_counterexample`, `lemma7_subspaceSqCos_gt`, `lemma7_sqCos_gt`, `lemma7_indepFun` | `MixtureGeometry.lean` |
| Appendix I-C, Lemma 8 (`lemma:u_d_sufficent`) | `lemma8_printed_counterexample`, `lemma8_heteroscedastic_cos_counterexample`, `perturbedThreshold`, `lemma8_subspaceSqCos_perturbation` | `MixtureGeometry.lean` |
| Appendix I-C, Lemma 9 (`lem:bound_single_ustar`) | `lemma9_beta_step_counterexample`, `lemma9_rankOne_candidate_miss_bound`, `lemma9_mixture_candidate_miss_bound` | `MixtureGeometry.lean`, `MixtureCandidate.lean` |
| Appendix I-C, Lemma 10 (`lemma:bound_of_C_d_mixture`) | `lemma10_printed_rho_counterexample`, `lemma10_mixture_candidate_miss_bound` | `MixtureCandidate.lean` |
| Section 4.3, Theorem 6 (`thm:bound_of_C_d_mixture`) | `mixtureClusterRSS`, `modifiedBICObj`, `mixtureCandidateSet`, `mixtureScreenedConfidenceSet`, `mixturePenaltyInterval`, `mixtureSeparationMin`, `pos_mixtureSeparationMin_of_injective`, `ae_pos_mixtureClusterRSS_of_minClusterCard_ge_three`, `theorem6_unguarded_singleton_counterexample`, `theorem6_mixture_screened_coverage_inProbability`, `theorem6_mixture_screened_coverage_tendstoRelInProbability`, `mixture_intended_domain_witness` | `MixtureCandidate.lean` |

---

## Scope & Expository / Empirical Material

- **Shared infrastructure used**: Standard `Mathlib` measure/probability/Gaussian/projection APIs; `TauCeti` distributions (`uniformMeasure`, `quantile`, `binomial`, `bernoulli`, `chiSquaredMeasure`, `betaMeasure`, `regularizedIncompleteBeta`, `fisherSnedecorMeasure`, `orderStatistic`, `sphereDirection`, `uniformSphereMeasure`); and `PaperLib` modules `PaperLib.Statistics.InferentialModel.Calibration` (`ProbabilityTheory.IsConfidenceRegion`), `PaperLib.Probability.Decision.NeymanPearson` (`ProbabilityTheory.dualConfidenceRegion`, `ProbabilityTheory.IsUMPTest`), `PaperLib.Probability.Combinatorics.SetBernoulli.Divisibility` (`ProbabilityTheory.TendstoRelInProbability`), and `PaperLib.Statistics.LinearModel.GaussianProjection`. Note that `ProbabilityTheory.IsConfidenceRegion` uses miscoverage level `1 - α` where Xie and Wang write confidence level `α`.
- **Statement discrepancies**: Ten discrepancies between the printed source and sound mathematical statements (together with formal counterexamples and repairs) are detailed in [Formalization Notes](#formalization-notes).
- **Expository, numerical, and simulation sections not formalized as Lean theorems**:
  - `ReproArchiveJune2022.tex`: Section 1 introduction (`89–203`); expository remarks Remarks 2.2–2.6 (`413–498`, though the empirical depth construction in Remark 2.4 is formalized via `empiricalDepthCdf`/`empiricalDepthRegion`); Algorithm 1 grid-search pseudocode (`451–463`, with empirical depth and mixture Monte-Carlo convergence formalized in `NuisanceCandidate.lean` and `MixtureInference.lean`); Poisson asymptotic discussion (`358–360`, subsumed generally by `theorem1_approx_coverage`); Remark 4.1 (`1310–1319`); Section 5 real-data and simulation study (190-subject SLC dataset, `mixAK` comparison, Table 4, Figures 3–6 at `1328–1434`); Section 6 concluding remarks (`1436–1467`); empirical tables and plots Tables 1–3 (`321–333, 601–622, 907–923`) and Figures 1–2 (`628–644, 804–810`).
  - `Appendix-BFF.tex`: Appendix II (`1–125`), an expository comparison of Bayesian, Fiducial, and Frequentist frameworks.

## Formalization Notes

This note documents statement discrepancies, boundary omissions, and intermediate proof typos encountered in the compiled LaTeX source of:

- Min-ge Xie and Peng Wang, *"Repro Samples Method for Finite- and Large-Sample Inferences"*, `arXiv:2206.06421v1` (`https://arxiv.org/abs/2206.06421`).

All references below cite exact locations in the compiled source files (`ReproArchiveJune2022.tex`, `Appendix_Poof_S3.tex`, and `Appendix_proofs_mixture.tex`). Each item includes a machine-checked counterexample to the literal printed formula and its sharp repair proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2206_06421`.

---

### 1. Remark 2.1: Swapped Borel Intervals and Open Endpoint in Bernoulli Indicator Model

- **Source location**: `ReproArchiveJune2022.tex:394–407` (Section 2.1, Remark 2.1).
- **Discrepancy**:
  1. For the generative model $Y = \mathbf{1}(U < \theta)$ with $U \sim \mathrm{Uniform}(0, 1)$, the printed Borel acceptance set $B_\alpha(\theta)$ swaps the intervals $[1-\alpha, 1]$ (printed for $\theta > 1/2$) and $[0, \alpha]$ (printed for $\theta < 1/2$). Under $Y = 1 \iff U < \theta$, achieving coverage $\ge \alpha$ while keeping small $\theta$ excluded when $Y = 1$ requires small $U$ when $\theta > 1/2$ and large $U$ when $\theta < 1/2$: specifically $B_\alpha(\theta) = [0, \alpha]$ for $\theta > 1/2$, $[(1-\alpha)/2, (1+\alpha)/2]$ at $\theta = 1/2$, and $[1-\alpha, 1]$ for $\theta < 1/2$.
  2. When the auxiliary domain is taken as $U_{\mathrm{set}} = (0, 1)$, the resulting confidence set at $y_{\mathrm{obs}} = 1$ is the half-open interval $(1 - \alpha, 1]$ rather than $[1 - \alpha, 1]$ (since $u = 1 - \alpha$ satisfies $u < \theta$ only for $\theta > 1 - \alpha$).
- **Formalization**:
  - Printed formula vs. repaired intervals: `remark21PrintedBox`, `remark21RepairedBox` (`Papers/arxiv_2206_06421/RemarkExamples.lean`).
  - Counterexample: `Papers.arxiv_2206_06421.remark21_printed_counterexample` proves at $\alpha = 0.95$ that $0.01 \in \Gamma_{\alpha}^{\mathrm{printed}}(1)$, $0.99 \in \Gamma_{\alpha}^{\mathrm{printed}}(0)$, and $1 - 0.95 \notin \Gamma_{\alpha}^{\mathrm{repaired}}(1)$ over $U_{\mathrm{set}} = (0, 1)$.
  - Repaired statements: `remark21_reproConfidenceSet_eq` proves $\Gamma_\alpha(1) = (1 - \alpha, 1]$ and $\Gamma_\alpha(0) = [0, \alpha]$ for $\alpha \in (1/2, 1)$, and `remark21_reproConfidenceSet_coverage` proves finite-sample coverage $\ge \alpha$ for all $\theta_0 \in [0, 1]$ and $\alpha \in (0, 1)$.

---

### 2. Example 2(B) & `ex:crq_b`: Censored Quantile Regression Details and Profiling

- **Source location**: `ReproArchiveJune2022.tex:585–596` (Section 2.3, Example 2(B)) and `ReproArchiveJune2022.tex:890–903` (Section 3.2, `ex:crq_b`).
- **Discrepancy**:
  1. Line 587 writes "medium $0$" for "median $0$" (though the general formulation applies to any target quantile level $\zeta$ with $\mathrm{cdf}_F(q) = \zeta$).
  2. The nuclear mapping $T_a(u, \theta) = \bigl(\sum_i x_i x_i^\top \mathbf{1}(x_i^\top \theta > 0)\bigr)^{-1} \sum_i x_i \mathbf{1}(x_i^\top \theta > 0)\mathbf{1}(u_i \le \zeta)$ implicitly requires invertibility of the active-set Gram matrix (`IsUnit (cqrGramMatrix x θ).det` on $\Theta$) and an intercept coordinate ($x_{i,0} = 1$) so that $\max(0, x_i^\top \theta_0 + \varepsilon_i) \le x_i^\top \theta_\zeta \iff \varepsilon_i \le q$.
  3. In `ex:crq_b` (lines 896–903), the printed equation writes $\mathbf{1}(u_i \le \tau)$ in place of the quantile level $\mathbf{1}(u_i \le \zeta)$, writes $T_a(u, \theta)$ in place of $u^*$, omits the empirical depth evaluation $D_{S_\theta}$ inside $F_{\mathcal{V} \mid D}(\cdot)$, and relies on the generalized estimating-equation version of nuisance profiling (`g(y, θ, u) = 0`) rather than $y = G_z(\theta, u)$.
- **Formalization**:
  - Repaired definitions & coverage: `cqrEstimatingEq`, `cqrGramMatrix`, `cqrNuclearMap`, `cqr_powell_le_iff`, `cqrEstimatingEq_eq_zero_of_powell`, `measureReal_mem_cqr_quantileCoupled_ge`, `measureReal_mem_cqr_empiricalDepth_ge`, `genProfileNuclearMap`, `genNuisanceConfidenceSet`, `lemma3_genProfile_empiricalDepth_eq`, `theorem3_genNuisanceConfidenceSet_coverage`, `cqrCoordConfidenceSet`, and `cqrCoordConfidenceSet_coverage` (`Papers/arxiv_2206_06421/RemarkExamples.lean`).
  - Explicit non-vacuity witness ($n = 2$, $p = 2$, $F = \mathcal{N}(0, 1)$, $\zeta = 1/2$, $\alpha = 1/2$): `Papers.arxiv_2206_06421.cqr_example2B_and_ex_crq_b_witness`.

---

### 3. Example 3: Classical Interval Endpoints for Realized Uniform Location Sample

- **Source location**: `ReproArchiveJune2022.tex:712–714` (Section 3.1, Example 3).
- **Discrepancy**: For $n = 3$, $y_{\mathrm{obs}} = (-0.430, 0.049, 0.371)$, and Irwin–Hall $97.5\%$ quantile $2.4687$, the printed text states $\widetilde{\Gamma}_\alpha(y_{\mathrm{obs}}) = (-0.6458, 0.6458)$ as if $\bar{y}_{\mathrm{obs}} = 0$. In fact $\sum_{i=1}^3 y_{\mathrm{obs}, i} = -0.010$ so $\bar{y}_{\mathrm{obs}} = -1/300 \ne 0$, shifting the exact classical interval to $(-9737/15000, 9637/15000) \approx (-0.6491, 0.6425)$. The strict inclusion $\Gamma_\alpha(y_{\mathrm{obs}}) = (-0.629, 0.570) \subset \widetilde{\Gamma}_\alpha(y_{\mathrm{obs}})$ still holds.
- **Formalization**:
  - `Papers.arxiv_2206_06421.example3_strict_subset_witness` (`Papers/arxiv_2206_06421/TestDuality.lean`) certifies the exact shifted classical interval, the exact repro interval $(-629/1000, 570/1000)$, and the strict subset relation $\Gamma_\alpha \subset \widetilde{\Gamma}_\alpha$.

---

### 4. Example 4(b): Existence Threshold on $\alpha$ for Cutoff $c_\alpha \in (0, 1)$

- **Source location**: `ReproArchiveJune2022.tex:793–796` (Section 3.1, Example 4(b)).
- **Discrepancy**: For $U_1, \dots, U_n \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{Uniform}(-1, 1)$ ($n \ge 2$), the cutoff equation $(c + 1)^n - 2^{n-1} c^n = 2^{n-1}(1 - \alpha)$ admits a solution $c \in (0, 1)$ if and only if $0 < \alpha < 1 - 2^{-(n-1)}$, because $p_n(c) = (c + 1)^n - 2^{n-1} c^n$ is strictly increasing on $[0, 1]$ with $p_n(0) = 1$ and $p_n(1) = 2^{n-1}$. At the paper's sample size $n = 5$ and level $\alpha = 0.95$ (Example 4, Table 2 / Figure 2), $1 - 2^{-4} = 0.9375 < 0.95$, so no solution $c \in (0, 1)$ exists; at $n = 20$ and $\alpha = 0.95$, $1 - 2^{-19} > 0.95$, so a unique solution $c \in (0, 1)$ exists.
- **Formalization**:
  - Exact characterization: `strictMonoOn_extremeOrderStatPoly`, `existsUnique_extremeOrderStat_cutoff`, `exists_extremeOrderStat_cutoff_iff` (`Papers/arxiv_2206_06421/TestDuality.lean`).
  - Counterexample / boundary witness: `Papers.arxiv_2206_06421.extremeOrderStat_cutoff_n5_and_n20_95`.
  - Exact coverage when a cutoff exists: `measureReal_mem_extremeOrderStat_reproInterval_ge`.

---

### 5. Lemma 3: Parameter Variable Mismatch in Empirical Depth Formula

- **Source location**: `ReproArchiveJune2022.tex:882` (Section 3.2, Lemma 3) and `Appendix_Poof_S3.tex:92`.
- **Discrepancy**: The printed empirical depth formula writes the matching condition inside $\nu(u; \theta, \widetilde{\theta})$ as $G_z(u^*, \widetilde{\theta}) = G_z(u, \widetilde{\theta})$ (evaluating the data-generating map on the right-hand side at the candidate nuisance parameter $\widetilde{\theta}$ instead of the true observed data $G_z(u, \theta)$), and `Appendix_Poof_S3.tex:92` similarly mixes $\theta$ and $\widetilde{\theta}$. In addition, the empty-fiber infimum defaults to $1$ (`insert 1 ...`).
- **Formalization**:
  - Counterexample: `Papers.arxiv_2206_06421.lemma3_printed_formula_counterexample` (`Papers/arxiv_2206_06421/NuisanceCandidate.lean`) exhibits a 2D standard Gaussian location model where `profileNu = 1` while the literal printed RHS equals `0`.
  - Repaired identities: `lemma3_profileNu_empiricalDepth_eq` (`Papers/arxiv_2206_06421/NuisanceCandidate.lean`) and the generalized estimating-equation version `lemma3_genProfile_empiricalDepth_eq` (`Papers/arxiv_2206_06421/RemarkExamples.lean`).

---

### 6. Condition (N1), Lemma 4 & Theorem 4: Conditional Probability and Reversed Jensen Inequality

- **Source location**: `ReproArchiveJune2022.tex:1013–1056` (Section 3.3, Condition (N1), Lemma 4, Theorem 4) and `Appendix_Poof_S3.tex:116–120`.
- **Discrepancy**:
  1. The printed proof in `Appendix_Poof_S3.tex:116–120` bounds the expected miss probability $\mathbb{E}_U[\mathbb{P}(U^* \notin S_N(U) \mid U)^N]$ above by $(1 - \mathbb{P}_{(U,U^*)}(U^* \in S_N(U)))^N$. Since $x \mapsto (1 - x)^N$ is convex on $[0, 1]$, Jensen's inequality gives the reverse bound $(1 - \mathbb{P})^N \le \mathbb{E}_U[(1 - \mathbb{P}(U^* \in S_N(U) \mid U))^N]$ (`jensen_reverse_miss_prob_ge`).
  2. Under the merely unconditional joint probability assumption $\mathbb{P}_{(U, U^*)}(U^* \in S_N(U)) \ge P_N$ (`UnconditionalConditionN1`), the candidate miss probability can strictly exceed $(1 - P_N)^N$ for all sufficiently large $N$.
  3. Line 1033 also contains a minor typographical slip writing $|\mathcal{V}_c| \to 0$ instead of $|\mathcal{V}_c| \to \infty$ (i.e., $N \to \infty$).
- **Formalization**:
  - Reverse Jensen proof & counterexample on `gaussianReal 0 1`: `jensen_reverse_miss_prob_ge` and `Papers.arxiv_2206_06421.lemma4_printed_unconditionalN1_counterexample` (`Papers/arxiv_2206_06421/NuisanceCandidate.lean`).
  - Repaired almost-sure conditional `ConditionN1` (`∀ᵐ u ∂μ_U, P_N ≤ μ_U.real (S_N u)`) and downstream guarantees: `lemma4_candidate_miss_prob_le`, `lemma4_selector_miss_prob_le`, `theorem4_markov_tail_le`, `theorem4_candidate_coverage_inProbability`, `theorem4_candidate_coverage_tendstoRelInProbability`.

---

### 7. Lemma 7: Signed vs. Squared Cosine in Spherical Concentration

- **Source location**: `Appendix_proofs_mixture.tex:78–120` (Appendix I-C, Lemma 7).
- **Discrepancy**: Lemma 7 prints the event using the unsquared directional correlation $\rho(v_1, v_2) > 1 - \gamma^2$ rather than $\rho(v_1, v_2)^2 > 1 - \gamma^2$ (note lines 79 and 82 also contain minor typos $W = \mathrm{diag}(U) M_0 \tau_0$ and $n - |\tau| - 1$). At $\gamma = 1$ on $\mathbb{R}^3$, the unsquared event $\{ \langle w_0, u^* \rangle > 0 \}$ has probability $\le 1/2$ by antipodal symmetry, strictly below the printed lower bound $\gamma^{n-2}\arcsin(\gamma)/(n - 1) = \pi / 4$. Using squared cosine `sqCos` restores symmetry and yields the beta-integral lower bound.
- **Formalization**:
  - Counterexample: `Papers.arxiv_2206_06421.lemma7_printed_unsquared_counterexample` (`Papers/arxiv_2206_06421/MixtureGeometry.lean`).
  - Repaired lemmas: `lemma7_subspaceSqCos_gt`, `lemma7_sqCos_gt`, and `lemma7_indepFun`.

---

### 8. Lemma 8: Missing $1/\sqrt{\gamma}$ Factor and Heteroscedastic Cosine Step in Perturbation Threshold $\widetilde{\gamma}_1$

- **Source location**: `Appendix_proofs_mixture.tex:122–204` (Appendix I-C, Lemma 8).
- **Discrepancy**:
  1. The printed perturbation threshold $\widetilde{\gamma}_1 = (1 - \sqrt{\gamma})\gamma_1 - \sqrt{2 - 2\sqrt{1 - \gamma^2}}$ omits a $1/\sqrt{\gamma}$ denominator on the chord-distance term $d = \sqrt{2 - 2\sqrt{1 - \gamma^2}}$, which enters when bounding $\| \widetilde{r} - r \| / \| r \|$ under residual norm ratio $\|(I - H_M) u\| / \|u\| > \sqrt{\gamma}$.
  2. Line 164 of `Appendix_proofs_mixture.tex` claims $\rho(W, U^*)^2 > 1 - \gamma^2 \implies \rho(U, U^*)^2 > 1 - \widetilde{\gamma}^2$ with $\widetilde{\gamma} = (\sigma_{\max}/\sigma_{\min})\gamma$ for $W = \mathrm{diag}(M_0 \sigma_0) U$. In the heteroscedastic regime ($\sigma_{\min} < \sigma_{\max}$), choosing $U^* = W$ gives $\rho(W, U^*)^2 = 1 > 1 - \gamma^2$ while $\rho(U, U^*)^2$ can be bounded away from $1$ independently of $\gamma$.
- **Formalization**:
  - Counterexample on $\mathbb{R}^6$ at $\gamma = 1/100$, $\gamma_1 = 1/2$: `Papers.arxiv_2206_06421.lemma8_printed_counterexample` (`Papers/arxiv_2206_06421/MixtureGeometry.lean`).
  - Heteroscedastic cosine counterexample on $\mathbb{R}^2$ ($\sigma_0 = (1, 2)$, $\gamma = 1/100$): `Papers.arxiv_2206_06421.lemma8_heteroscedastic_cos_counterexample` (`Papers/arxiv_2206_06421/MixtureGeometry.lean`).
  - Repaired threshold & lemma: `perturbedThreshold` and `lemma8_subspaceSqCos_perturbation`.

---

### 9. Lemma 9: Beta Inequality, MGF Scaling, and Heteroscedastic Bounds

- **Source location**: `Appendix_proofs_mixture.tex:209–400` (Appendix I-C, Lemma 9).
- **Discrepancy**: The proof and statement of Lemma 9 contain several numerical and algebraic discrepancies:
  1. Line 336 (used at line 334) claims $B((n - |\tau|)/2, |\tau|/2) \ge ((n - |\tau|)/2)^{-|\tau|/2}$, which fails for instance at $n = 8, \tau = 3$.
  2. Lines 276 and 316 set $t = 1/(3\sigma_{\min})$ (while lines 279 and 313 write $1/(3\sigma_{\min}^2)$ in the exponent as if $t = 1/(3\sigma_{\min}^2)$); both choices violate the Gaussian moment-generating finiteness requirement $1 - 2\sigma_{\max}^2 t > 0$ whenever $\sigma_{\max}$ is sufficiently larger than $\sigma_{\min}$ (e.g., at $\sigma_{\min} = 1, \sigma_{\max} = 2$).
  3. Several exponent and constant factors in the upper bound for $\lambda$ (e.g., line 381 writes $\widetilde{\gamma}^{1/2}$ instead of $\widetilde{\gamma}$) and the $C^{\mathrm{II}}$ tail term (e.g., missing squares, $1/2$ factors, and $(n - \tau)/2 - 1$ vs. $(n - \tau)/2$ in the Beta density power) do not match verbatim. In addition, lines 224–229 formulate `RSS(M_τ, U*)` using a single rank-one projection onto $\mathrm{span}(M_\tau) + \mathrm{span}(U^*)$ (`rankOneBeats`), whereas Eq. (24) (`ReproArchiveJune2022.tex:1268`) minimizes `modifiedBICObj` over cluster-wise $(\mu_\tau, \sigma_\tau)$ (`mixtureClusterRSS`).
- **Formalization**:
  - Counterexample to the Beta lower bound ($n = 8, \tau = 3$) and both MGF parameter choices ($t = 1/(3\sigma_{\min})$ and $t = 1/(3\sigma_{\min}^2)$ at $\sigma_{\min} = 1, \sigma_{\max} = 2$): `Papers.arxiv_2206_06421.lemma9_beta_step_counterexample` (`Papers/arxiv_2206_06421/MixtureGeometry.lean`).
  - Repaired general heteroscedastic ($\sigma_{\min} \le \sigma_0(k) \le \sigma_{\max}$) 5-term rank-one projection bound (avoiding Lemma 8's flawed $\rho(W, U^*) \to \rho(U, U^*)$ step via inverse-noise-scaled projection subspaces): `lemma9_rankOne_candidate_miss_bound` (`Papers/arxiv_2206_06421/MixtureGeometry.lean`).
  - Repaired explicit finite-$\gamma$ heteroscedastic bound for the cluster-wise `modifiedBICObj` candidate set `mixtureCandidateSet` (under the cluster-size $\ge 3$ repair): `lemma9_mixture_candidate_miss_bound` (`Papers/arxiv_2206_06421/MixtureCandidate.lean`).

---

### 10. Lemma 10 & Theorem 6: Cluster-Size Guard, Signal Separation, and Unnormalized $\rho(U, U^*)$

- **Source location**: `ReproArchiveJune2022.tex:1290, 1295, 1302–1306` (Section 4.3, Theorem 6) and `Appendix_proofs_mixture.tex:211, 381, 404–428` (Appendix I-C, Lemma 10).
- **Discrepancy**:
  1. **Small clusters**: If competing partitions $\tau < \tau_0$ in the candidate pool $\Upsilon$ may contain 1-point or 2-point clusters, two degrees of freedom $(\mu_k, \sigma_k)$ can interpolate two observations $(y_i, y_j)$ on any draw $u^*$ with $u^*_i \ne u^*_j$, making $\mathrm{RSS}(M) \le \mathrm{RSS}(M_0)$ and strictly lowering the modified BIC objective so that $(\tau_0, M_0)$ has candidate hit probability $0$. Requiring every cluster in every partition $\kappa \in \Upsilon$ to have size $\ge 3$ ensures almost-sure positivity of non-equivalent residual sums of squares (`ae_pos_mixtureClusterRSS_of_minClusterCard_ge_three`).
  2. **Signal separation $C_{\min}$**: The printed expression checks $\tau \ne \tau_0$ and omits the projection matrix $H_{M_\tau}$ (`Mixture` residual projection $\|(I - H_M) M_0 \mu_0\|$), whereas under minimal identifiable parameterizations it must minimize $\|(I - H_{M_\tau}) M_0 \mu_0\|$ over partitions with $\tau \le \tau_0$ and distinct cluster spans (`κ.2.clusterSpan ≠ M₀.clusterSpan`), as encoded in `mixtureSeparationMin`.
  3. **Unnormalized $\rho(U, U^*)$**: Both `ReproArchiveJune2022.tex:1304` and `Appendix_proofs_mixture.tex:406, 408` define $\rho(U, U^*) = \frac{\|(I - H_{U^*}) U\|}{\|U^*\|}$, omitting $\|U\|$ from the denominator. Consequently, $\rho(U, U^*)$ can be arbitrarily small even when $U \perp U^*$ provided $\|U\| \ll \|U^*\|$. Normalizing by $\|U\|$ yields the genuine angular sine distance $\|(I - H_{U^*}) U\| / \|U\|$, restoring the intermediate bound $\delta + [1 - \mathbb{P}\{\|(I - H_{U^*}) U\| / \|U\| \le \gamma_\delta\}]^N$ alongside $\delta + (1 - \gamma_\delta^{n-1}/(n-1))^N$.
  4. **Notation**: `ReproArchiveJune2022.tex:1304` writes $(\tau_0, M_0) \in \Xi'_\alpha$ instead of $\tau_0 \in \Xi'_\alpha$ (while `ReproArchiveJune2022.tex:1304` and `Appendix_proofs_mixture.tex:406` already include $\sigma_{\max}/\sigma_{\min}$ in $\Lambda_\delta$, in contrast to `Appendix_proofs_mixture.tex:381` which writes $\widetilde{\gamma}^{1/2}$), and `Appendix_proofs_mixture.tex:421` swaps $P_\delta$ and $1 - P_\delta$.
- **Formalization**:
  - Counterexample on $n = 8, \tau_0 = 3$: `Papers.arxiv_2206_06421.theorem6_unguarded_singleton_counterexample` (`Papers/arxiv_2206_06421/MixtureCandidate.lean`).
  - Counterexample to the unnormalized printed distance $\|(I - H_{U^*}) U\| / \|U^*\|$: `Papers.arxiv_2206_06421.lemma10_printed_rho_counterexample` (`Papers/arxiv_2206_06421/MixtureCandidate.lean`).
  - Repaired definitions & theorems: `mixturePenaltyInterval`, `mixtureSeparationMin`, `pos_mixtureSeparationMin_of_injective`, `ae_pos_mixtureClusterRSS_of_minClusterCard_ge_three`, `lemma9_mixture_candidate_miss_bound`, `lemma10_mixture_candidate_miss_bound`, `theorem6_mixture_screened_coverage_inProbability`, and `theorem6_mixture_screened_coverage_tendstoRelInProbability`.
  - Joint intended-domain witness ($n = 9, \tau_0 = 2$, heteroscedastic $\sigma_0 = (1, 2)$, $\alpha = 0.95$, $\delta = 0.01$): `Papers.arxiv_2206_06421.mixture_intended_domain_witness`.
