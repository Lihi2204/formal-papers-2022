# Timely Multi-Process Estimation with Erasures (`arXiv:2209.11213v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Karim Banawan, Ahmed Arafa, and Karim G. Seddik, *Timely Multi-Process
Estimation with Erasures* (`arXiv:2209.11213v1`).

## Source & Attribution

- **Title**: Timely Multi-Process Estimation with Erasures
- **Authors**: Karim Banawan, Ahmed Arafa, and Karim G. Seddik
- **Copyright**: Copyright © 2022 Karim Banawan, Ahmed Arafa, and Karim G. Seddik (retained under
  the Creative Commons license below)
- **Source**: [https://arxiv.org/abs/2209.11213](https://arxiv.org/abs/2209.11213)
  (`arXiv:2209.11213v1`, submitted 2022-09-22); staged LaTeX source in
  `main_Asilomar.tex`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (full legal text at
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The licensed material is provided as-is and without warranties, as
  stated in Section 5 of the CC BY 4.0 license
  ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2209_11213/` and
  `Papers/arxiv_2209_11213.lean`, together with this `README.md`, are an AI-generated formalization
  adapted from the source preprint: mathematical definitions, lemmas, theorems, and proofs have been
  translated and formalized in Lean 4 and augmented with concrete benchmark instantiations from
  Section V. No endorsement by or affiliation with the original authors or copyright holders is
  implied.

## Scope & Foundational Assumptions

- **Canonical carriers**:
  - Ornstein–Uhlenbeck transition kernels and stationary Gaussian measures are constructed directly
    on Mathlib's `ProbabilityTheory.Kernel` and `ProbabilityTheory.gaussianReal`
    (`ouTransitionKernel`, `ouTransitionLaw`, `ouStationaryLaw`, `ouTransitionKernel_add`,
    `invariant_ouTransitionLaw`), verifying Chapman–Kolmogorov composition, stationary Gaussian
    invariance, the exact conditional expectation
    $\hat{X}_t^{[k]} = X_{\tilde{S}_i^{[k]}}^{[k]} e^{-\theta_k(t - \tilde{S}_i^{[k]})}$, and
    conditional mean square error $\frac{\sigma_k^2}{2\theta_k}\left(1 - e^{-2\theta_k(t - \tilde{S}_i^{[k]})}\right)$.
  - Fractional programming in Theorem 1 reuses
    `PaperLib.Optimization.NonlinearProgramming.Dinkelbach` (`Optimization.dinkelbachObj`,
    `Optimization.dinkelbachVal`, `Optimization.isMinOn_div_iff_isMinOn_dinkelbachObj`).
  - Renewal strong-law limits in Lemma 1 reuse `Mathlib.Probability.StrongLaw`
    (`ProbabilityTheory.strong_law_ae`).
  - Exponential service delays, Erlang stage convolutions, geometric/negative-binomial trial counts,
    and the normalized lower incomplete Gamma function reuse `ProbabilityTheory.expMeasure`,
    `ProbabilityTheory.gammaMeasure`, `ProbabilityTheory.geometricMeasure`,
    `TauCeti.Probability.gammaPDFReal`, `TauCeti.Probability.negativeBinomialMeasure`, and
    `TauCeti.regularizedGamma`, assembled into the canonical probability measure
    `epochServiceMeasure` via `MeasureTheory.Measure.sum` and proved equal to the compound
    multi-process total service law in `CompoundServiceLaw.lean`.

## Section-to-Module Map

Top-level umbrella: [`Papers/arxiv_2209_11213.lean`](Papers/arxiv_2209_11213/)
(`namespace Papers.arxiv_2209_11213`).

| Module | Source section (`main_Asilomar.tex`) | Main declarations |
| :--- | :--- | :--- |
| [`SystemModel.lean`](Papers/arxiv_2209_11213/SystemModel.lean) | Section II — System Model (Eqs. (1)–(11), lines 73–127) | `ouStationaryVar`, `ouInnovationVar`, `ouEvolution`, `ouTransitionKernel`, `ouTransitionKernel_add`, `ouTransitionLaw`, `ouStationaryLaw`, `invariant_ouTransitionLaw`, `MeetsTotalSamplingConstraint`, `MeetsStochasticTotalSamplingConstraint`, `MeetsMAFSamplingConstraint`, `MeetsStochasticMAFSamplingConstraint`, `deliveryTime`, `aoi`, `IsMAFChoice`, `mmseEstimate`, `instMSE`, `agePenaltyMSE`, `instMSE_le_integral_sq_sub_ouTransitionLaw`, `longTermAvgMSE`, `longTermAvgMSE_stationary` |
| [`SpecialFunctions.lean`](Papers/arxiv_2209_11213/SpecialFunctions.lean) | Section IV — Incomplete Gamma, Negative-Binomial Weights, and `epochServiceMeasure` | `normIncompleteGamma`, `normIncompleteGamma_eq_integral`, `hasDerivAt_normIncompleteGamma`, `normIncompleteGamma_succ`, `negBinomWeight`, `tsum_negBinomWeight`, `tsum_mul_negBinomWeight`, `epochServiceMeasure`, `isProbabilityMeasure_epochServiceMeasure`, `ae_pos_epochServiceMeasure`, `integral_id_epochServiceMeasure`, `integral_epochServiceMeasure_eq_tsum` |
| [`StationaryReformulation.lean`](Papers/arxiv_2209_11213/StationaryReformulation.lean) | Section III — Stationary Policies, Lemma 1, and Remark 1 (Eqs. (12)–(21), lines 132–191) | `interReceptionEpoch`, `stationaryEpochGamma`, `epochMSEIntegral_closed_form`, `integral_epochMSEIntegral_expMeasure`, `wald_identity_of_indep`, `wald_geom_service_time`, `ae_tendsto_renewalEpochRatio_of_slln`, `tendsto_expected_samplingTime_div_of_renewal`, `meetsStochasticMAFSamplingConstraint_iff_meetsOneWaitConstraint`, `meetsStochasticMAFSamplingConstraint_iff_meetsOneWaitConstraint_of_epoch`, `policyStationaryAvgMSE`, `oneWaitStationaryAvgMSE`, `lemma1_oneWait_problem_equiv`, `lemma1_stochasticMAF_singleWait_equiv`, `remark1_constraint_inactive_of_mu_lt_fmax`, `bindingAvgWait`, `remark1_strictMonoOn_bindingAvgWait_eps` |
| [`ThresholdFunctions.lean`](Papers/arxiv_2209_11213/ThresholdFunctions.lean) | Section IV — Threshold Series $H(\tau)$, $H^{-1}$, $F_k(\tau)$, $G_{\boldsymbol{\theta},\boldsymbol{\sigma}}(\tau)$, $G_{\boldsymbol{\theta},\boldsymbol{\sigma}}^{-1}$ (Eqs. (30)–(31), lines 215–240) | `erlangWaitTerm`, `erlangLaplaceTerm`, `epochWaitH`, `epochCDF`, `hasDerivAt_epochWaitH`, `strictMonoOn_epochWaitH`, `epochWaitHInv`, `epochWaitH_epochWaitHInv`, `epochLaplaceF`, `hasDerivAt_epochLaplaceF`, `marginalMSEG`, `totalStationaryVar`, `strictMono_marginalMSEG`, `marginalMSEGInv`, `marginalMSEG_marginalMSEGInv` |
| [`CompoundServiceLaw.lean`](Papers/arxiv_2209_11213/CompoundServiceLaw.lean) | Section IV — Compound Negative-Binomial–Exponential Service Law (lines 201, 219, 265) | `hasLaw_sum_iid_geometricMeasure`, `measure_sum_iid_geometric_eq_negBinomWeight`, `measureReal_sum_iid_geometric_eq_negBinomWeight`, `hasLaw_compound_sum_expMeasure_epochServiceMeasure`, `hasLaw_multiProcess_totalService_epochServiceMeasure`, `marginalMSEG_eq_sum_expMeasure` |
| [`StochasticDominance.lean`](Papers/arxiv_2209_11213/StochasticDominance.lean) | Section V — Negative-Binomial Stochastic Dominance in $\epsilon$ and $K$ | `strictAntiOn_tsum_negBinomWeight_eps`, `strictMonoOn_tsum_negBinomWeight_eps`, `tsum_negBinomWeight_succ_lt`, `tsum_negBinomWeight_lt_succ`, `strictAntiOn_epochWaitH_eps`, `epochWaitH_succ_lt`, `strictMonoOn_epochWaitHInv_eps`, `epochWaitHInv_lt_succ`, `strictAntiOn_epochLaplaceF_eps`, `epochLaplaceF_succ_lt` |
| [`ThresholdPolicy.lean`](Papers/arxiv_2209_11213/ThresholdPolicy.lean) | Section IV — Threshold Policy Functionals and General Policy Expectations over `epochServiceMeasure` | `thresholdWaitPolicy`, `thresholdEpochDuration`, `thresholdProcessMSENum`, `thresholdSumMSENum`, `thresholdSumMSE`, `cumMarginalMSE`, `cumMarginalMSE_sub_threshold_ge`, `cumMarginalMSE_sub_threshold_gt`, `epochServicePDF`, `policyExpectedWait`, `policyExpectedDuration`, `policyExpectedMSENum`, `policySumMSE`, `integrable_cumMarginalMSE_of_integrable` |
| [`OptimalThreshold.lean`](Papers/arxiv_2209_11213/OptimalThreshold.lean) | Section IV — Theorem 1, Canonical Dinkelbach Auxiliary Problem, and KKT Stationarity (Eqs. (22)–(33), lines 195–271) | `unconstrainedThresholdGap`, `unconstrainedOptThreshold`, `constrainedThreshold`, `optimalThreshold`, `optimalSumMSE`, `optimalWaitPolicy`, `thm1_beta_star_eq`, `thm1_optimalThreshold_eq_max`, `thm1_threshold_and_beta_unique`, `thm1_lagrangian_stationarity`, `thm1_lagrangian_stationarity_explicit_eta`, `feasibleWaitPolicies`, `thm1_dinkelbachVal_eq_zero`, `thm1_dinkelbachVal_eq_zero_iff`, `thm1_isGLB_dinkelbachObj_zero_iff`, `thm1_optimalWaitPolicy_minimizes_sumMSE`, `thm1_optimalWaitPolicy_ae_unique` |
| [`CausalBridge.lean`](Papers/arxiv_2209_11213/CausalBridge.lean) | Sections III–IV — Section III ↔ IV Bridge, Exact $(K=1,\epsilon=0)$ Causal Equivalence, and Causal `w(Z_prev)` Disproof (lines 201–224, 260) | `mem_feasibleWaitPolicies_iff_meetsOneWaitConstraint`, `mem_feasibleWaitPolicies_iff_meetsOneWaitConstraint_expMeasure`, `sumMSEPenalty_oneWaitStationaryAvgMSE_eq_policySumMSE`, `epochServiceMeasure_one_zero`, `causal_singleProcess_noErasure_avgMSE_eq_policySumMSE`, `causalPolicyExpectedMSENum`, `causalPolicySumMSE`, `sumMSEPenalty_oneWaitStationaryAvgMSE_causal_eq`, `thm1_causal_strictly_beaten_by_const`, `thm1_causal_not_isMinOn`, `thm1_causal_disproof_nonvacuous` |
| [`ComparativeStatics.lean`](Papers/arxiv_2209_11213/ComparativeStatics.lean) | Section V — Comparative Statics in $\epsilon$, $K$, and $f_{\max}$ (lines 280–302) | `samplingConstraintArg`, `optimalThreshold_eq_unconstrained_of_mu_le_fmax`, `strictMonoOn_constrainedThreshold_eps`, `strictMonoOn_optimalThreshold_eps`, `strictMonoOn_optimalSumMSE_eps`, `constrainedThreshold_lt_succ`, `optimalThreshold_sym_lt_succ`, `optimalSumMSE_sym_lt_succ`, `antitoneOn_optimalThreshold_fmax`, `antitoneOn_optimalSumMSE_fmax`, `marginalMSEGInv_const_eq_log` |
| [`BenchmarkSystems.lean`](Papers/arxiv_2209_11213/BenchmarkSystems.lean) | Section V — Mean-Reversion Comparative Statics and Figures 2–4 Benchmark Systems (lines 280–315) | `strictAntiOn_ouStationaryVar_theta`, `totalStationaryVar_lt_of_theta_lt`, `marginalMSEG_lt_of_theta_lt`, `cumMarginalMSE_lt_of_theta_lt`, `optimalSumMSE_lt_of_theta_lt`, `fig2Theta`, `fig2Sigma`, `fig2_binding_threshold_zero`, `thm1_nonvacuous_fig2`, `fig3_marginalMSEGInv`, `fig3_K2_fmax095_eps0_binding`, `fig4Theta`, `fig4Sigma`, `fig4_binding_threshold_of_mem_Icc`, `fig4_binding_witness_half_zero`, `fig4_optimalThreshold_15_eps0_lt`, `not_antitoneOn_fig4_optimalThreshold_15_eps0`, `strictAntiOn_fig4_optimalSumMSE` |

## Intended-Domain Non-Vacuity & Benchmark Systems

[`BenchmarkSystems.lean`](Papers/arxiv_2209_11213/BenchmarkSystems.lean) and [`CausalBridge.lean`](Papers/arxiv_2209_11213/CausalBridge.lean)
instantiate the concrete multi-process Ornstein–Uhlenbeck benchmark systems analyzed in Section V
(note that plots and numerical curves in Section V are represented by exact algebraic identities
and parameter-monotonicity theorems):

- **Figure 2 asymmetric 2-process system** ($K = 2$, $\boldsymbol{\theta} = [0.1, 0.5]$,
  $\boldsymbol{\sigma} = [\sigma_1^2, \sigma_2^2] = [1, 2]$, $\mu = 1$): verifies joint positivity of
  all parameters, evaluates the total stationary variance $7$ and initial marginal penalty $11 / 6$,
  certifies strict binding at $f_{\max} = 0.5, \epsilon = 0$ (`fig2_binding_threshold_zero`),
  proves strict monotonicity of $\tau^*$ in $\epsilon \in [0, 1)$ for all $f_{\max} > 0$, proves
  constraint inactivity at $f_{\max} = 1.5$, instantiates full Theorem 1 optimality and Dinkelbach
  vanishing in `thm1_nonvacuous_fig2`, and instantiates the causal disproof in
  `thm1_causal_disproof_nonvacuous`.
- **Figure 3 symmetric $K$-process system** ($\theta_k = 0.5$, $\sigma_k^2 = 1$, $\mu = 1$):
  evaluates $G_{\boldsymbol{\theta}, \boldsymbol{\sigma}}(\tau) = K\left(1 - \frac{1}{2}e^{-\tau}\right)$
  and its closed-form inverse $G_{\boldsymbol{\theta}, \boldsymbol{\sigma}}^{-1}(\beta) = -\ln\!\left(2\left(1 - \frac{\beta}{K}\right)\right)$,
  proves strict increase of both $\tau^*$ and $\beta^*$ in $K \ge 1$, and certifies binding at
  $K = 2, f_{\max} = 0.95, \epsilon = 0$ (`fig3_K2_fmax095_eps0_binding`).
- **Figure 4 parametric 2-process system** ($K = 2$, $\sigma_1^2 = 2$, $\sigma_2^2 = 1$,
  $\theta_1 = 0.5$, $\theta_2 \in [0.1, 1]$, $\mu = 1$): proves independence of the binding
  threshold from $\theta_2$ when $f_{\max} = 0.5$ across the full interval $\theta_2 \in [0.1, 1]$
  at $\epsilon = 0$ (`fig4_binding_threshold_of_mem_Icc`, `fig4_binding_witness_half_zero`), proves
  strict decrease of both the total stationary variance $2 + \frac{1}{2\theta_2}$ and the Theorem 1
  optimal sum MSE $\beta^*$ across $\theta_2 \in [0.1, 1]$ for all $f_{\max} > 0$, and refutes
  global antitonicity of $\theta_2 \mapsto \tau^*(\theta_2)$ at $f_{\max} = 1.5, \epsilon = 0$
  (`fig4_optimalThreshold_15_eps0_lt`, `not_antitoneOn_fig4_optimalThreshold_15_eps0`).

## Formalization Notes

1. **Section IV causal vs. same-epoch waiting formulation (`main_Asilomar.tex:201, 210–224, 260`,
   `arXiv:2209.11213v1`)**:
   - The prose at `main_Asilomar.tex:201` describes the waiting policy $w(\tilde{Y})$ as a
     deterministic function of the *previous* epoch's total service time $\tilde{Y}$, whereas the
     Lagrangian stationarity condition (`main_Asilomar.tex:260`) and Theorem 1's closed-form
     characterization (`main_Asilomar.tex:210–224`) optimize `policySumMSE`
     ($\mathbb{E}[\mathrm{cumMarginalMSE}(Z + w(Z))] / \mathbb{E}[Z + w(Z)]$ on a single epoch
     service realization $Z \sim \text{epochServiceMeasure } K \; \mu \; \epsilon$).
   - `Papers.arxiv_2209_11213.sumMSEPenalty_oneWaitStationaryAvgMSE_eq_policySumMSE` bridges
     Section III's `oneWaitStationaryAvgMSE` to `policySumMSE` under the same-epoch surrogate
     $W_0 = w(Z)$ with $Y_{\text{last}} \perp Z$, and
     `Papers.arxiv_2209_11213.causal_singleProcess_noErasure_avgMSE_eq_policySumMSE` proves that
     at $K = 1, \epsilon = 0$ the literal causal model (where $Y_{\text{last}} = Z_{\text{prev}}$
     is independent of $Z_{\text{curr}} = Y_{\text{curr}}$) coincides exactly with `policySumMSE`.
   - Under the decoupled causal formulation `causalPolicySumMSE` with independent
     $Z_{\text{prev}}, Z_{\text{curr}} \sim \text{epochServiceMeasure } K \; \mu \; \epsilon$ and
     $W_0 = w(Z_{\text{prev}})$ (bridged to Section III by
     `Papers.arxiv_2209_11213.sumMSEPenalty_oneWaitStationaryAvgMSE_causal_eq`), strict convexity
     of `cumMarginalMSE` implies that the feasible constant waiting policy
     $w_{\text{const}} \equiv H(\tau^*)$ strictly improves upon Theorem 1's threshold policy
     `optimalWaitPolicy` for all valid parameters: proved under standard Lean axioms in
     `Papers.arxiv_2209_11213.thm1_causal_strictly_beaten_by_const` and
     `Papers.arxiv_2209_11213.thm1_causal_not_isMinOn`, with unconditional non-vacuity witness
     `Papers.arxiv_2209_11213.thm1_causal_disproof_nonvacuous`.
2. **Section V Figure 4 unconstrained threshold monotonicity in $\theta_2$
   (`main_Asilomar.tex:301`, `arXiv:2209.11213v1`)**:
   - The prose at `main_Asilomar.tex:301` remarks that for $f_{\max} = 1.5$ the optimal threshold
     $\tau^*$ is monotonically decreasing in $\theta_2 \in [0.1, 1]$. For the Figure 4 parameters
     ($\sigma_1^2 = 2$, $\sigma_2^2 = 1$, $\theta_1 = 0.5$, $\mu = 1$) at $\epsilon = 0$, $\tau^*$
     is not globally antitone on $[0.1, 1]$: `Papers.arxiv_2209_11213.fig4_optimalThreshold_15_eps0_lt`
     and `Papers.arxiv_2209_11213.not_antitoneOn_fig4_optimalThreshold_15_eps0` certify under
     standard Lean axioms that $\tau^*(19/20) \le 43/46 < \tau^*(1)$.
3. **Section V Figure 4 prose vs. caption parameters (`main_Asilomar.tex:301, 312`,
   `arXiv:2209.11213v1`)**:
   - Line 301 specifies $\sigma_1^2 = 2, \sigma_2^2 = 1, \theta_1 = 0.5$, whereas the caption of
     Figure 4 (line 312) lists $\sigma_1^2 = 1, \theta_1 = 1$ (and Figures 3–4 do not state a
     specific value of $\epsilon$). `BenchmarkSystems.lean` adopts the line 301 parameters
     (`fig4Theta`, `fig4Sigma`), matching the plotted MMSE curves in `Threshold_theta.eps.png`.
4. **Section V Figures 2 and 3 numerical threshold-regime remarks (`main_Asilomar.tex:289, 299`,
   `arXiv:2209.11213v1`)**:
   - In Figure 3 at $f_{\max} = 0.95$ (`main_Asilomar.tex:299`), the prose notes that $\tau^*$
     matches the unconstrained threshold for $K = 1, 2$ and binds for $K > 2$; at $K = 2, \epsilon = 0$,
     the sampling constraint already binds strictly
     (`Papers.arxiv_2209_11213.fig3_K2_fmax095_eps0_binding`). Similarly, in Figure 2 at
     $f_{\max} = 0.95$ (`main_Asilomar.tex:289`), the rounded prose transition $\epsilon^* = 0.7$
     occurs numerically near $\epsilon^* \approx 0.696$.
