# Quickest Change Detection with Leave-One-Out Density Estimation (`arXiv:2211.00223v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the preprint:

- **Title**: *Quickest Change Detection with Leave-one-out Density Estimation*
- **Authors**: Yuchen Liang and Venugopal V. Veeravalli
- **Identifier**: `arXiv:2211.00223v2` (submitted 31 October 2022)

## Source & Attribution

- **Title**: *Quickest Change Detection with Leave-one-out Density Estimation*
- **Author(s)**: Yuchen Liang, Venugopal V. Veeravalli
- **Copyright**: Copyright © 2022 the author(s), retained under the Creative Commons Attribution
  4.0 International license.
- **Source**: https://arxiv.org/abs/2211.00223 (formalized version: `arXiv:2211.00223v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  https://creativecommons.org/licenses/by/4.0/, full legal code at
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The original work is licensed without warranties of any kind as
  set forth in Section 5 of `CC BY 4.0` (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2211_00223/`
  and the accompanying documentation (`README.md`) are
  an AI-generated formalization adapted from `arXiv:2211.00223v2`, translating the paper's
  definitions, lemmas, theorems, proofs, and analytical Gaussian benchmark setup into Lean 4. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

During formalization of Yuchen Liang and Venugopal V. Veeravalli, *"Quickest Change Detection with
Leave-one-out Density Estimation"*, `arXiv:2211.00223v2` (`main.tex`),
three mathematical discrepancies in intermediate proofs and auxiliary lemmas were identified and
resolved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with compiling
counterexamples and sharp repaired theorems:

1. **Leave-One-Out Sample Count `n - k` vs. Window Length `n - k + 1` in Lemma II.1**:
   - **Source location (`arXiv:2211.00223v2`)**: `main.tex`, Section II,
     Lemma II.1 (`main.tex:165–208`). On a window $[k, n]$ ($k < n$), there are
     $n - k + 1$ observations $X_k, \dots, X_n$, while each leave-one-out estimator
     $\widehat{p}^{n,k}_{-i}$ is trained on the $n - k$ observations $X^{n,k}_{-i}$ (`main.tex:174`
     and `213`), with $\mathrm{MISE}(p, \widehat{p}^{n,k}_{-i}) \leq C_3 / (n - k)^{\beta_1}$.
   - **Mathematical detail**: Substituting $\mathrm{MISE}(p, \widehat{p}^{n,k}_{-i}) \leq C_3 / (n - k)^{\beta_1}$
     into the sum of $n - k + 1$ variance terms (`main.tex:202–205`) yields
     $$\mathrm{Var}_p\!\left(\sum_{i=k}^n \log \frac{p(X_i)}{\widehat{p}^{n,k}_{-i}(X_i)}\right)
       \leq \frac{\overline{\zeta} C_3}{\underline{\zeta}^2}
         \frac{(n - k + 1)^2}{(n - k)^{\beta_1}}.$$
     Because $n - k < n - k + 1$, we have $(n - k)^{-\beta_1} > (n - k + 1)^{-\beta_1}$ whenever
     $\beta_1 > 0$. Since $n - k + 1 \leq 2(n - k)$ for all $k < n$, the polynomial rate
     $(n - k + 1)^{2 - \beta_1}$ in Eq. (2) (`main.tex:151–154`) holds for all $k < n$ with adjusted
     constant $C_2 = 2^{\beta_1} \overline{\zeta} C_3 / \underline{\zeta}^2$ (or with the literal
     constant $C_2 = \overline{\zeta} C_3 / \underline{\zeta}^2$ when the MISE bound is indexed by
     $n - k + 1$).
   - **Formalization**:
     - Counterexample:
       [`Papers.arxiv_2211_00223.exists_lemma_Dest_unadjusted_variance_counterexample`](Papers/arxiv_2211_00223/DensityEstimator.lean)
       exhibits a concrete product probability space (`Bool × Bool`) with uniform reference measure,
       $p \equiv 1$, $k = 1, n = 2$, $\underline{\zeta} = 9/10$, $\overline{\zeta} = 11/10$,
       $C_3 = 1/100$, $\beta_1 = 3/4 \in (0, 1)$, $\beta_2 = 5/4 \in (1, 2)$, and a
       sample-homogeneous LOO estimator satisfying Eq. (4) (`main.tex:168–170`) and
       $\mathrm{MISE} \leq C_3 / (2 - 1)^{\beta_1}$ whose total log-ratio variance strictly exceeds
       $(\overline{\zeta} C_3 / \underline{\zeta}^2)(2 - 1 + 1)^{2 - \beta_1}$.
     - Repaired theorems:
       [`Papers.arxiv_2211_00223.lemma_Dest_totalVariance`](Papers/arxiv_2211_00223/DensityEstimator.lean),
       [`Papers.arxiv_2211_00223.lemma_Dest_totalVariance_rpow`](Papers/arxiv_2211_00223/DensityEstimator.lean),
       [`Papers.arxiv_2211_00223.lemma_Dest`](Papers/arxiv_2211_00223/DensityEstimator.lean),
       [`Papers.arxiv_2211_00223.lemma_Dest_pos_and_rate_range`](Papers/arxiv_2211_00223/DensityEstimator.lean),
       and
       [`Papers.arxiv_2211_00223.lemma_Dest_totalVariance_of_succ_mise`](Papers/arxiv_2211_00223/DensityEstimator.lean).

2. **Unstated Support-Containment Hypothesis in Lemma II.1**:
   - **Source location (`arXiv:2211.00223v2`)**: `main.tex`, Section II,
     Lemma II.1 (`main.tex:167–170` and `188–192`). Line 169 states
     Eq. (4) only on $x \in \mathrm{supp}(p)$, whereas step $(*)$ (`main.tex:188–192`)
     adds $\int_{\mathrm{supp}(p)} (\widehat{p}_i(x) - p(x))\,dx$ and therefore requires
     $\int_{\mathrm{supp}(p)} \widehat{p}_i(x)\,dx = 1$.
   - **Formalization**:
     - Counterexample:
       [`Papers.arxiv_2211_00223.exists_lemma_Dest_kl_without_support_containment_counterexample`](Papers/arxiv_2211_00223/DensityEstimator.lean)
       constructs $p = \mathbf{1}_{[0,1]}$ and
       $\widehat{p} = \frac{3}{4}\mathbf{1}_{[0,1]} + \frac{1}{400}\mathbf{1}_{(1,101]}$ on
       $(\mathbb{R}, \mathrm{volume})$ with $\underline{\zeta} = 3/4$, $\overline{\zeta} = 1$,
       $C_3 = 101/1600$, $\beta_1 = 1/2$, satisfying Eq. (4) on
       $\mathrm{supp}(p) = [0, 1]$ and $\mathrm{MISE} \leq C_3 / (2 - 1)^{\beta_1}$, yet
       $\mathrm{KL\text{-}loss} = \log(4/3) \geq 1/4 > 101/1200 = (C_3 / \underline{\zeta}) / (2 - 1)^{\beta_1}$.
     - Repaired theorems: `SatisfiesBoundedSupportDensity` includes
       `∀ ω, ∫ x in densitySupport p, pHat ω x ∂μ = 1`, under which
       [`Papers.arxiv_2211_00223.densityKL_le_inv_mul_integratedSqError`](Papers/arxiv_2211_00223/DensityEstimator.lean),
       [`Papers.arxiv_2211_00223.lemma_Dest_klLoss`](Papers/arxiv_2211_00223/DensityEstimator.lean),
       [`Papers.arxiv_2211_00223.lemma_Dest_klLoss_rate`](Papers/arxiv_2211_00223/DensityEstimator.lean),
       and [`Papers.arxiv_2211_00223.lemma_Dest`](Papers/arxiv_2211_00223/DensityEstimator.lean)
       hold unconditionally.

3. **Dependent Leave-One-Out Product vs. Sum in Lemma III.1**:
   - **Source location (`arXiv:2211.00223v2`)**: `main.tex`, Section III-B,
     Lemma III.1 (`main.tex:355–398`, especially `383–392`).
   - **Mathematical detail**: While the single-sample conditional expectation identity
     $\mathbb{E}_\infty[\widehat{p}^{n,k}_{-i}(X_i) / p_0(X_i)] = 1$ (`main.tex:390–392`) holds for each
     individual index $i \in [k, n]$, the event $\sum_{i=k}^n \widehat{Z}^{n,k}_i(X_i) \geq b$ (`main.tex:384`)
     is equivalent to the **product**
     $\prod_{i=k}^n (\widehat{p}^{n,k}_{-i}(X_i) / p_0(X_i)) \geq e^b$ rather than the sum
     $\sum_{i=k}^{k+m_\alpha} \exp(\widehat{Z}^{n,k}_i(X_i)) \geq e^b$ written at `main.tex:385`. Because
     $X_i$ enters the training sample $X^{n,k}_{-j}$ of $\widehat{p}^{n,k}_{-j}$ for $j \neq i$, the
     factors across $i \in [k, n]$ are mutually dependent, so unit marginal expectations do not
     prevent $\mathbb{E}_\infty[\prod_{i=k}^n (\widehat{p}^{n,k}_{-i}(X_i) / p_0(X_i))]$ from
     exceeding $1$.
   - **Formalization**:
     - Counterexample:
       [`Papers.arxiv_2211_00223.exists_lemma_fa_arl_counterexample`](Papers/arxiv_2211_00223/FalseAlarm.lean)
       exhibits an infinite i.i.d. sequence on $(\mathbb{N} \to \mathrm{Fin}\,30, \mathbb{P}_\infty)$
       with uniform pre-change density $p_0 \equiv 1$ and a shift-invariant, strictly positive,
       bounded-support window LOO density estimator satisfying `IsWindowLOOEstimator`,
       `SatisfiesBoundedSupportDensity`, and
       $\mathbb{E}_\infty[\widehat{p}^{n,k}_{-i}(X_i) / p_0(X_i)] = 1$ for all $k \leq i \leq n$,
       yet achieving $\mathbb{E}_\infty[\widehat{\tau}(b_\alpha)] \leq 60 < 100 = \alpha^{-1}$ at
       $\alpha = 1/100, m = 1$.
     - Repaired theorems:
       [`Papers.arxiv_2211_00223.integral_exp_looLLR_eq_one`](Papers/arxiv_2211_00223/FalseAlarm.lean),
       [`Papers.arxiv_2211_00223.tartakovsky_block_arl_lower_bound`](Papers/arxiv_2211_00223/FalseAlarm.lean),
       [`Papers.arxiv_2211_00223.tartakovsky_exp_arl_lower_bound`](Papers/arxiv_2211_00223/FalseAlarm.lean),
       [`Papers.arxiv_2211_00223.lemma_fa`](Papers/arxiv_2211_00223/FalseAlarm.lean),
       and
       [`Papers.arxiv_2211_00223.looCusumStoppingTime_mem_falseAlarmClass`](Papers/arxiv_2211_00223/FalseAlarm.lean)
       establish Lemma III.1 and Theorem III.3 (`theorem_opt`) under the window likelihood-ratio
       product condition $\mathbb{E}_\infty[\prod_{i=k}^n (\widehat{p}^{n,k}_{-i}(X_i) / p_0(X_i))] \leq 1$.
       This product condition holds for sequentially ordered (causal/one-sided) or suitably
       normalized window LOO estimators (as verified by `exists_theorem_opt_joint_witness`),
       whereas unconstrained two-sided symmetric LOO density estimators (including symmetric
       LOO-KDEs) can violate it with product expectation strictly greater than $1$ (as in
       `exists_lemma_fa_arl_counterexample`).

## Mathematical Scope

All declarations in this formalization are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external megatheorems (including full
first-principles proofs of Lai's 1998 universal WADD lower bound and Tartakovsky's block-window ARL
lower bound). In Section IV, all analytical components of the Gaussian mean-shift benchmark (exact
KL divergence, WL-GLR-CuSum closed-form window maximizer, bandwidth schedule, and valid window
schedule) are formalized; the empirical Monte Carlo simulation curves plotted in Figure 1 are
numerical experiments rather than mathematical theorems.

1. **Section II — Density Estimation Definitions & LOO-KDE
   ([`DensityDefs.lean`](Papers/arxiv_2211_00223/DensityDefs.lean))**:
   - Probability densities with respect to a reference measure $\mu$ (`IsDensityWithRespectTo`),
     density support (`densitySupport`), Kullback–Leibler divergence (`densityKL`) bridged to
     `InformationTheory.klDiv` (`toReal_klDiv_withDensity_eq_densityKL`), integrated squared error
     (`integratedSqError`), stochastic KL loss (`klLoss`, `SatisfiesKLLossRate`,
     Eq. (1), `main.tex:139`), mean integrated squared error (`mise`,
     Eq. (3), `main.tex:157`), total log-ratio variance (`totalLogRatioVariance`,
     `SatisfiesTotalVarianceRate`, Eq. (2), `main.tex:151`), and bounded-support density
     bounds (`SatisfiesBoundedSupportDensity`, Eq. (4), `main.tex:168`).
   - Conditional Fubini identity `integral_log_ratio_eq_klLoss` proving
     $\mathbb{E}_p[\log(p(X_i) / \widehat{p}^{n,k}_{-i}(X_i))] = \mathbb{E}_p[D(p \Vert \widehat{p}^{n,k}_{-i})]$.
   - Leave-one-out kernel density estimator `looKDE` (Eq. (6), `main.tex:211`) bridged to
     `ProbabilityTheory.scaledKernel` and `ProbabilityTheory.parzenRosenblattKDE`
     (`looKDE_eq_inv_mul_sum_scaledKernel`, `looKDE_eq_parzenRosenblattKDE`), together with
     nonnegativity, measurability, integrability, normalization (`isDensityWithRespectTo_looKDE`),
     and leave-one-out sample invariance (`looKDE_eq_of_eqOn_erase`, `looKDE_update_self`).

2. **Section II — Lemma II.1
   ([`DensityEstimator.lean`](Papers/arxiv_2211_00223/DensityEstimator.lean))**:
   - Deterministic KL-to-ISE and log-ratio second-moment bounds
     (`densityKL_le_inv_mul_integratedSqError`, `integral_mul_sq_log_div_le_mul_integratedSqError`)
     under `SatisfiesBoundedSupportDensity`.
   - Expected KL bound `lemma_Dest_klLoss`, rate corollary `lemma_Dest_klLoss_rate`
     ($C_1 = C_3 / \underline{\zeta}$), single-sample and total variance bounds
     (`variance_log_ratio_le_mul_mise`, `totalLogRatioVariance_le_mul_sum_mise`,
     `lemma_Dest_totalVariance`, `lemma_Dest_totalVariance_rpow`,
     `lemma_Dest_totalVariance_of_succ_mise`), and combined theorems `lemma_Dest` and
     `lemma_Dest_pos_and_rate_range`.
   - Compiling counterexamples `exists_lemma_Dest_unadjusted_variance_counterexample` (refuting the
     unadjusted `n - k` vs. `n - k + 1` variance constant with $\beta_1 = 3/4, \beta_2 = 5/4$) and
     `exists_lemma_Dest_kl_without_support_containment_counterexample` (showing support containment
     $\int_{\mathrm{supp}(p)} \widehat{p} = 1$ is necessary for Lemma II.1), plus continuous-density
     non-vacuity witness `exists_boundedSupportDensity_real_witness`.

3. **Section III-A — QCD Model, Filtration & Classical Metrics
   ([`QCDModel.lean`](Papers/arxiv_2211_00223/QCDModel.lean))**:
   - Natural observation filtration `obsFiltration` (`MeasureTheory.Filtration`), past-future
     independence (`indep_obsFiltration_future`), pre-change law equality on $\mathcal{F}_{\nu - 1}$
     (`measure_eq_on_obsFiltration_preChange`), and change-of-measure identity
     (`measure_postChange_eq_setLIntegral_prod_ratio`).
   - Lorden's WADD (`postChangeDelay`, `condPostChangeDelay`, `waddAt`, `waddENNReal`, `wadd`,
     Eq. (7), `main.tex:262`), pre-change ARL (`preChangeARL`), False Alarm Rate (`falseAlarmRate`),
     false-alarm constraint class `falseAlarmClass` (Eq. (9), `main.tex:271`, enforcing
     `MeasureTheory.IsStoppingTime ℱ τ`), Page's CuSum statistic and stopping time bridged to
     `ProbabilityTheory.cusumProcess` and `ProbabilityTheory.cusumStoppingTime`
     (`pageCusumStat_eq_cusumProcess`, `pageCusumStoppingTime_eq_cusumStoppingTime`,
     Eq. (10), `main.tex:285`), true log-likelihood ratio (`trueLLR`, `trueWindowSum`), Lai's tail
     conditions (`SatisfiesLaiUpper`, `SatisfiesLaiLower`, Eq. (12), `main.tex:300`,
     Eq. (13), `main.tex:305`), and Chebyshev's lower-tail inequality (`chebyshev_sum_lower_tail_le`).

4. **Section III-A — Lai's (1998) Universal WADD Lower Bound
   ([`LaiLowerBound.lean`](Papers/arxiv_2211_00223/LaiLowerBound.lean))**:
   - Complete first-principles proof of Lai's (1998) Theorem 1 (Eq. (15), `main.tex:319`) under
     standard Lean axioms: `lai_waddENNReal_lower_bound_step`, `lai_waddENNReal_lower_bound`,
     `lai_inf_waddENNReal_lower_bound`, and `lai_wadd_lower_bound`.

5. **Section III-B — LOO-CuSum & False-Alarm Control — Lemma III.1
   ([`FalseAlarm.lean`](Papers/arxiv_2211_00223/FalseAlarm.lean))**:
   - Leave-one-out CuSum test (`looLLR`, `looWindowRange`, `looWindowSum`, `looCusumStat`,
     `looAuxStoppingTime`, `looCusumStoppingTime`, `IsWindowLOOEstimator`,
     `isWindowLOOEstimator_looKDE`, `isStoppingTime_looCusumStoppingTime`, Eq. (16), `main.tex:328`,
     Eq. (17), `main.tex:333`), window schedule `IsValidWindowSchedule` (Eq. (18), `main.tex:338`),
     threshold rule `looThreshold` (Eq. (19), `main.tex:358`), and
     `tendsto_looThreshold_div_abs_log`.
   - Single-sample ratio expectation identity `integral_exp_looLLR_eq_one`, window stopping-time
     bound `measureReal_looAuxStoppingTime_le_of_lintegral_prod_le_one`, union bound
     `measureReal_looCusumStoppingTime_window_le`, Tartakovsky's block-window ARL lower bound
     (`tartakovsky_block_arl_lower_bound`, `tartakovsky_exp_arl_lower_bound`), repaired Lemma III.1
     (`lemma_fa`, `looCusumStoppingTime_mem_falseAlarmClass`, holding for all $0 < \alpha \leq 1$
     and $m \geq 1$), and the direct ARL counterexample `exists_lemma_fa_arl_counterexample` on
     `ℕ → Fin 30`.

6. **Section III-B — Detection Delay Upper Bound — Lemma III.2
   ([`DelayBound.lean`](Papers/arxiv_2211_00223/DelayBound.lean))**:
   - Block length `delayBlockSize` (Eq. (22), `main.tex:539`), shift invariance
     `measure_looWindowSum_shift_eq`, geometric block WADD upper bound
     `wadd_le_of_block_failure_prob` proved via `condExp_indep_eq` and `indep_obsFiltration_future`,
     two-term decomposition `measureReal_looWindowSum_lt_le_add` (Eq. (25), `main.tex:591`),
     sample discrepancy `looSampleDiscrepancy` and Chebyshev bound `chebyshev_loo_discrepancy_le`
     (Eq. (26), `main.tex:607`; Eq. (27), `main.tex:615`), Case 1 and Case 2 parameter schedules
     (`delayCase1_identity`, `delayCase2_identity`), true-LLR threshold shift
     `delay_true_llr_threshold_le`, single-block failure bound
     `measureReal_looWindowSum_lt_le_two_mul_sq`, and unconditional Lemma III.2 (`lemma_delay`,
     `lemma_delay_looThreshold`) with asymptotic rate assumptions quantified eventually as
     $n_b \to \infty$ (`main.tex:138`).

7. **Section III-B & Section IV — First-Order Asymptotic Optimality — Theorem III.3
   & Gaussian Mean-Shift Benchmark
   ([`Optimality.lean`](Papers/arxiv_2211_00223/Optimality.lean))**:
   - Window-schedule admissibility `eventually_one_le_and_mul_le_two_of_isValidWindowSchedule` and
     Theorem III.3 (`theorem_opt`), proving false-alarm admissibility and first-order asymptotic
     optimality of `looCusumStoppingTime` relative to the infimum over `falseAlarmClass`.
   - Section IV analytical Gaussian mean-shift benchmark (`isDensityWithRespectTo_gaussianPDFReal`,
     `gaussianMeanShiftLLR_eq`, `densityKL_gaussianPDFReal_unit`, `densityKL_gaussianMeanShift`,
     `wlGlrWindowStat`, `wlGlrWindowStat_ge`, `wlGlrWindowStat_attained_of_pos`, `fig1Bandwidth`,
     `gaussianWindowSchedule`, `isValidWindowSchedule_gaussianWindowSchedule`).
   - Joint intended-domain non-vacuity witness `exists_theorem_opt_joint_witness` on `ℕ → ℝ` with a
     genuinely data-dependent window LOO estimator (`pHat`), simultaneously verifying all hypotheses
     of `theorem_opt` (including $1 < \beta_2 < 2$, `SatisfiesLaiUpper`, and `SatisfiesLaiLower` via
     sub-Gaussian concentration).

## Section-to-Module Mapping

| Paper Section / Result | Source Reference (`main.tex`) | Lean Module | Key Declarations |
| :--- | :--- | :--- | :--- |
| Section II: KL loss, MISE, variance & LOO-KDE | Eqs. (1)–(4), (6) (`main.tex:135–218`) | [`DensityDefs.lean`](Papers/arxiv_2211_00223/DensityDefs.lean) | `IsDensityWithRespectTo`, `densityKL`, `toReal_klDiv_withDensity_eq_densityKL`, `integratedSqError`, `klLoss`, `mise`, `totalLogRatioVariance`, `SatisfiesKLLossRate`, `SatisfiesTotalVarianceRate`, `SatisfiesBoundedSupportDensity`, `integral_log_ratio_eq_klLoss`, `looKDE`, `looKDE_eq_parzenRosenblattKDE`, `isDensityWithRespectTo_looKDE` |
| Section II: Lemma II.1 | Lemma II.1 (`main.tex:165–208`) | [`DensityEstimator.lean`](Papers/arxiv_2211_00223/DensityEstimator.lean) | `densityKL_le_inv_mul_integratedSqError`, `variance_log_ratio_le_mul_mise`, `lemma_Dest_klLoss`, `lemma_Dest_klLoss_rate`, `totalLogRatioVariance_le_mul_sum_mise`, `lemma_Dest_totalVariance`, `lemma_Dest_totalVariance_rpow`, `lemma_Dest_totalVariance_of_succ_mise`, `lemma_Dest`, `lemma_Dest_pos_and_rate_range`, `exists_lemma_Dest_unadjusted_variance_counterexample`, `exists_lemma_Dest_kl_without_support_containment_counterexample`, `exists_boundedSupportDensity_real_witness` |
| Section III-A: Classical QCD, filtration, Page CuSum & Lai conditions | Eqs. (7)–(13) (`main.tex:254–310`) | [`QCDModel.lean`](Papers/arxiv_2211_00223/QCDModel.lean) | `obsFiltration`, `indep_obsFiltration_future`, `measure_eq_on_obsFiltration_preChange`, `measure_postChange_eq_setLIntegral_prod_ratio`, `waddAt`, `waddENNReal`, `wadd`, `preChangeARL`, `falseAlarmRate`, `falseAlarmClass`, `pageCusumStat_eq_cusumProcess`, `pageCusumStoppingTime_eq_cusumStoppingTime`, `trueLLR`, `SatisfiesLaiUpper`, `SatisfiesLaiLower` |
| Section III-A: Lai's (1998) universal WADD lower bound | Eq. (15) (`main.tex:319–323`) | [`LaiLowerBound.lean`](Papers/arxiv_2211_00223/LaiLowerBound.lean) | `measurable_of_isStoppingTime`, `lai_waddENNReal_lower_bound_step`, `lai_waddENNReal_lower_bound`, `lai_inf_waddENNReal_lower_bound`, `lai_wadd_lower_bound` |
| Section III-B: LOO-CuSum, window schedule & Lemma III.1 | Eqs. (16)–(19), Lemma III.1 (`main.tex:327–398`) | [`FalseAlarm.lean`](Papers/arxiv_2211_00223/FalseAlarm.lean) | `looLLR`, `looWindowSum`, `looCusumStat`, `looAuxStoppingTime`, `looCusumStoppingTime`, `IsWindowLOOEstimator`, `isWindowLOOEstimator_looKDE`, `isStoppingTime_looCusumStoppingTime`, `IsValidWindowSchedule`, `looThreshold`, `tendsto_looThreshold_div_abs_log`, `integral_exp_looLLR_eq_one`, `tartakovsky_block_arl_lower_bound`, `lemma_fa`, `looCusumStoppingTime_mem_falseAlarmClass`, `exists_lemma_fa_arl_counterexample` |
| Section III-B: Lemma III.2 (detection delay upper bound) | Lemma III.2, Eqs. (22)–(31) (`main.tex:527–669`) | [`DelayBound.lean`](Papers/arxiv_2211_00223/DelayBound.lean) | `delayBlockSize`, `measure_looWindowSum_shift_eq`, `wadd_le_of_block_failure_prob`, `measureReal_looWindowSum_lt_le_add`, `looSampleDiscrepancy`, `mean_and_variance_loo_discrepancy_le`, `chebyshev_loo_discrepancy_le`, `delayCase1_identity`, `delayCase2_identity`, `delay_true_llr_threshold_le`, `measureReal_looWindowSum_lt_le_two_mul_sq`, `lemma_delay`, `lemma_delay_looThreshold` |
| Section III-B & Section IV: Theorem III.3 & Gaussian benchmark | Theorem III.3, Fig. 1 (`main.tex:675–685, 812–830`) | [`Optimality.lean`](Papers/arxiv_2211_00223/Optimality.lean) | `eventually_one_le_and_mul_le_two_of_isValidWindowSchedule`, `theorem_opt`, `isDensityWithRespectTo_gaussianPDFReal`, `gaussianMeanShiftLLR_eq`, `densityKL_gaussianPDFReal_unit`, `densityKL_gaussianMeanShift`, `wlGlrWindowStat`, `wlGlrWindowStat_ge`, `wlGlrWindowStat_attained_of_pos`, `fig1Bandwidth`, `gaussianWindowSchedule`, `isValidWindowSchedule_gaussianWindowSchedule`, `exists_theorem_opt_joint_witness` |
