# Maximum Likelihood Estimation for Left-Truncated Log-Logistic Distributions (`arXiv:2210.15155v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper *Maximum likelihood estimation for left-truncated log-logistic distributions with a given truncation point*.

## Formalization Notes

Formalization of *Maximum likelihood estimation for left-truncated log-logistic distributions with a given truncation point* by Markus Kreer, Ayşe Kızılersü, Jake Guscott, Lukas Christopher Schmitz, and Anthony W. Thomas (`arXiv:2210.15155v1`, source file `loglogistic_paper_final.tex`).

Two minor (Case 1) discrepancies were found in compiled statements of the preprint. Both have concrete formal counterexamples and adjusted formulations in Lean 4 under standard Lean axioms, leaving all downstream results (`thm:exist` and `thm:master`) intact. No major theorems or corollaries are refuted.

---

### 1. Theorem `thm:profile` (2): Boundary Partial Derivative in $\lambda$ for $0 < \beta < \beta_C$

- **Source location**: `loglogistic_paper_final.tex:273-280` (`arXiv:2210.15155v1`), Theorem `thm:profile` (2).
- **Source statement**: For $0 < \beta \le \beta_C$, the paper states that the first-order equation
  $$\left.\frac{\partial \varphi(\lambda, \beta)}{\partial \lambda}\right|_{\lambda = \hat{\lambda}} = 0$$
  has the unique solution $\hat{\lambda} = 0$.
- **Note**: While the right-hand derivative at $\lambda = 0$ does vanish at the threshold $\beta = \beta_C$ (`Papers.arxiv_2210_15155.derivWithin_objectivePhi_zero_eq_zero_of_eq_betaCrit`), for every $0 < \beta < \beta_C$ the right-hand derivative of $\lambda \mapsto \varphi(\lambda, \beta)$ on $[0, \infty)$ at $\lambda = 0$ is strictly negative:
  $$\left.\frac{\partial^+ \varphi(\lambda, \beta)}{\partial \lambda}\right|_{\lambda = 0} = N(1 - 2q(\beta)) < 0$$
  (`Papers.arxiv_2210_15155.derivWithin_objectivePhi_zero_eq`, `Papers.arxiv_2210_15155.derivWithin_objectivePhi_zero_neg_of_lt_betaCrit`), and $\partial_\lambda \varphi(\lambda, \beta) < 0$ for all $\lambda > 0$ (`Papers.arxiv_2210_15155.deriv_objectivePhi_lambda_neg_of_le_betaCrit`). Consequently, $\partial_\lambda \varphi(\lambda, \beta) = 0$ has no solution in $[0, \infty)$ when $0 < \beta < \beta_C$.
- **Counterexample theorem** (`Papers/arxiv_2210_15155/ProfileLocus.lean`):
  - `Papers.arxiv_2210_15155.derivWithin_objectivePhi_zero_neg_example`: for the sample $X = (2, 4)$ and $\beta = 1/2$, we have $X_i > 1$, $X_0 \ne X_1$, $0 < \beta < \beta_C$, negative right-hand derivative at $\lambda = 0$ and on all of $[0, \infty)$, and no $\lambda \in [0, \infty)$ satisfying `derivWithin (fun l ↦ objectivePhi X l β) (Ici 0) lam = 0`.
- **Adjusted formulation** (`Papers/arxiv_2210_15155/ProfileLocus.lean`):
  - The cleared rational score equation $k(\lambda) = \ell(\lambda)$ (Eq. `eq:lambda_new`, obtained by clearing the $N/\lambda$ factor from $\partial_\lambda \varphi$) has $\lambda = 0$ as its unique solution on $[0, \infty)$ for all $0 < \beta \le \beta_C$ (`Papers.arxiv_2210_15155.clearedMleScore_eq_zero_iff_of_le_betaCrit`).
  - Furthermore, $\lambda \mapsto \varphi(\lambda, \beta)$ is strictly decreasing on $[0, \infty)$ (`Papers.arxiv_2210_15155.strictAntiOn_objectivePhi_lambda_of_le_betaCrit`), so $\hat{\lambda} = 0$ is indeed the unique global maximizer of $\varphi(\cdot, \beta)$ on $[0, \infty)$ (`Papers.arxiv_2210_15155.objectivePhi_lt_zero_of_le_betaCrit`). All downstream uses in `thm:exist` and `thm:master` hold verbatim.

---

### 2. Equation (`eq:KS`): Sign Reversal in the Second Branch of the Kolmogorov–Smirnov Formula

- **Source location**: `loglogistic_paper_final.tex:395` (`arXiv:2210.15155v1`), Eq. (`eq:KS`).
- **Source statement**: Under the standing MLE setup and the standard tacit order-statistic convention $X_1 \le \dots \le X_N$, writes the discrete Kolmogorov–Smirnov distance at fitted parameters $(\hat{\lambda}, \hat{\beta})$ as
  $$D = \max_{1 \le i \le N} \max\left(\frac{i}{N} - F(X_i \mid \hat{\lambda}, \hat{\beta}),\; \frac{i - 1}{N} - F(X_i \mid \hat{\lambda}, \hat{\beta})\right).$$
- **Note**:
  - Because $\frac{i - 1}{N} - F(X_i) < \frac{i}{N} - F(X_i)$ for every $i$, the second branch in the literal expression (`Papers.arxiv_2210_15155.ksStatLiteral`) is redundant (never exceeding the first branch and frequently negative), whereas the standard order-statistic formula requires $F(X_i) - \frac{i - 1}{N}$ (i.e. $F(X_i) - \frac{i}{N}$ in `0`-indexed `Fin N`) to capture the left-limit deviation $\sup_t (F(t) - \hat{F}_N(t))$. Moreover, the MLE score equation `mleScoreLambda = 0` at $x_L = 1$ enforces $\frac{1}{N}\sum_{i=1}^N F(X_i \mid \hat{\lambda}, \hat{\beta}) = \frac{1}{2}$, so genuine MLE counterexamples occur for $N \ge 3$ (while $N = 2$ collapses `F_0 + F_1 = 1`).
- **Counterexample theorems** (`Papers/arxiv_2210_15155/GoodnessOfFit.lean`):
  - `Papers.arxiv_2210_15155.ksStatLiteral_second_branch_neg_example`: for the sorted distinct sample $X = (e^{1/40}, e^{10}, e^{10 + 1/40})$ with $x_L = 1$ (satisfying $X_i > 1$, distinctness, and $\beta_C < \beta_0$) and any interior MLE $(\hat{\lambda}, \hat{\beta}) \in (0, \infty)^2$ solving `mleScoreLambda X 1 lam_hat β_hat = 0` and `mleScoreBeta X 1 lam_hat β_hat = 0`, the literal second branch is strictly negative at indices $0$ and $1$ and `ksStatLiteral` strictly underestimates `ProbabilityTheory.kolmogorovSmirnovDist`.
  - `Papers.arxiv_2210_15155.ksStatLiteral_lt_kolmogorovSmirnovDist_example`: proves existence of a global interior MLE $(\hat{\lambda}, \hat{\beta}) \in (0, \infty)^2$ on $X = (e^{1/40}, e^{10}, e^{10 + 1/40})$ (via `exists_global_max_objectivePhi_of_betaCrit_lt_betaZero`) maximizing both $\varphi$ and $\ln L_{LT}$, at which the literal second branch is strictly negative and `ksStatLiteral < ProbabilityTheory.kolmogorovSmirnovDist` against `leftTruncLogLogisticMeasure (scaleFromLambda lam_hat β_hat) β_hat 1`.
- **Adjusted formulation** (`Papers/arxiv_2210_15155/GoodnessOfFit.lean`):
  - `Papers.arxiv_2210_15155.ksStatOrder` replaces the second branch by $F(X_i) - \frac{i}{N}$ (for `0`-indexed `i : Fin N`), and `Papers.arxiv_2210_15155.kolmogorovSmirnovDist_empirical_eq_ksStatOrder` proves that for any nonempty `Monotone` sample $X : \mathrm{Fin}\, N \to \mathbb{R}$ and any $\alpha, \beta > 0$, $x_L \ge 0$, `ksStatOrder X (leftTruncLogLogisticCDFReal α β xL)` equals `ProbabilityTheory.kolmogorovSmirnovDist` between the empirical measure and `leftTruncLogLogisticMeasure α β xL`.

## Source & Attribution

- **Title**: *Maximum likelihood estimation for left-truncated log-logistic distributions with a given truncation point*
- **Author(s)**: Markus Kreer, Ayşe Kızılersü, Jake Guscott, Lukas Christopher Schmitz, Anthony W. Thomas
- **Copyright**: Copyright © 2022 Markus Kreer, Ayşe Kızılersü, Jake Guscott, Lukas Christopher Schmitz, Anthony W. Thomas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.15155 (`arXiv:2210.15155v1`); arXiv stat.ME (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Scope

All declarations in `Papers/arxiv_2210_15155/` live inside `namespace Papers.arxiv_2210_15155`, contain zero `sorry`s, and are verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) without external megatheorem axioms or conjecture axioms.

- **Formalized mathematical content**: All compiled theoretical definitions, formulas, lemmas, propositions, theorems, and corollaries across Sections 1, 2, 3.1–3.2 (`eq:KS`, `eq:AD`, truncation percentage $p$, critical-value interpolation `eq:interpol`, Table `tab:theta` coefficient constants, scale recovery), Section 4.1, and Section 5 (including Appendix `sec:ineq2`), together with Case 1 repairs for two minor source discrepancies documented in [Formalization Notes](#formalization-notes) and explicit non-vacuity witnesses inhabiting both parameter regimes ($\beta_C < \beta_0$ and $\beta_0 \le \beta_C$).
- **Empirical / numerical artifacts outside pure theorem scope**: Monte Carlo quantile tables (Appendix `tab:AD_85`–`tab:KS_99`), illustrative plots (Figures 1–4), and the Section 3.3 empirical data-fitting runs are numerical/empirical outputs not formalized as proofs; however, the underlying analytical objects (compact coercivity box $[\beta_1, \beta_2] \times [0, \lambda_1]$, profile locus $\Lambda(\beta)$, rational curve intersections $k(\lambda) = \ell(\lambda)$, and the interpolation formula `eq:interpol` with Table `tab:theta` coefficients) are formalized.

---

## Canonical Upstream Building Blocks

The formalization builds directly on canonical shared carriers and theorems rather than duplicating probability or analysis foundations:

- **Log-logistic distribution**: `TauCeti.Probability.logLogisticMeasure`, `TauCeti.Probability.logLogisticPDFReal`, `TauCeti.Probability.logLogisticPDF` (`TauCeti.Probability.Distributions.LogLogistic.Basic`).
- **Pareto distribution**: `ProbabilityTheory.paretoMeasure`, `ProbabilityTheory.paretoPDFReal`, `ProbabilityTheory.paretoPDF` (`Mathlib.Probability.Distributions.Pareto`).
- **Conditioning & CDFs**: `ProbabilityTheory.cond` (`Mathlib.Probability.ConditionalProbability`), `ProbabilityTheory.cdf`.
- **Empirical CDF & Kolmogorov–Smirnov distance**: `ProbabilityTheory.kolmogorovSmirnovDist`, `ProbabilityTheory.empiricalCdfOfFintype` (`PaperLib.Statistics.Nonparametric.EmpiricalCdf`), `TauCeti.Probability.empiricalMeasureOfFintype`.
- **Analytic implicit function theorem & root continuity**: `ContDiffOn.exists_isOpen_contDiffOn_implicitFunction` (`TauCeti.Analysis.Calculus.ImplicitFunctionTheorem`), `Polynomial.eventually_rel_roots_norm_sub_lt` (`TauCeti.Analysis.Polynomial.ContinuityOfRoots.Basic`).

---

## Module Map

| Module | Topic |
|:--- |:--- |
| [`Papers/arxiv_2210_15155.lean`](Papers/arxiv_2210_15155/) | Root umbrella exporting all nine submodules |
| [`Distribution.lean`](Papers/arxiv_2210_15155/Distribution.lean) | Left-truncated log-logistic PDF, CDF, measure, quantile, and Lemma 1 (Scaling Property) |
| [`Likelihood.lean`](Papers/arxiv_2210_15155/Likelihood.lean) | $\lambda = \alpha^\beta$ reparametrization, $\ln L_{LT}$, scores, normalized objective $\varphi$, $\beta_0$, $q$, $\beta_C$ |
| [`ParetoLimit.lean`](Papers/arxiv_2210_15155/ParetoLimit.lean) | $L^1(\mathbb{R})$ convergence to Pareto and limiting MLE equations (Lemma `thm:Pareto`) |
| [`ExistenceBounds.lean`](Papers/arxiv_2210_15155/ExistenceBounds.lean) | Boundary expansion (`thm:asympt`), convexity (`thm:trivial`, `thm:Jensen`), coercivity (`thm:bounds`) |
| [`GoodnessOfFit.lean`](Papers/arxiv_2210_15155/GoodnessOfFit.lean) | KS (`eq:KS` + Case 1 repair), AD (`eq:AD`), truncation percentage $p$, `eq:interpol`/`tab:theta`, scale recovery |
| [`ProfileLambda.lean`](Papers/arxiv_2210_15155/ProfileLambda.lean) | Locus $\Lambda(\beta)$, continuity (`thm:Lambda`), Ostrowski root continuity, simple root & real analyticity |
| [`ProfileLocus.lean`](Papers/arxiv_2210_15155/ProfileLocus.lean) | Profile locus theorems (`thm:profile` + Case 1 repair, `eq:min_lambda`), $\tilde{\varphi}$ (`eq:profilelikelihood`), `eq:master` |
| [`IdenticalSample.lean`](Papers/arxiv_2210_15155/IdenticalSample.lean) | Identical-sample necessity and non-existence of finite maxima / interior MLEs (`thm:identical`) |
| [`MainTheorems.lean`](Papers/arxiv_2210_15155/MainTheorems.lean) | Interior existence vs. Pareto boundary maximum (`thm:exist`), dichotomy & degeneration (`thm:master`, `eq:Pareto_beta0`), regime witnesses |

---

## Paper-to-Lean Correspondence

| Paper Reference | Description | Key Lean Declarations (`Papers.arxiv_2210_15155.*`) |
|:--- |:--- |:--- |
| Sec. 1, Eqs. (`eq:pdf_trunc`)–(`eq:Xll_trunc`) | Truncated PDF, CDF, conditioned law, quantile | `leftTruncLogLogisticPDFReal`, `leftTruncLogLogisticCDFReal`, `leftTruncLogLogisticMeasure`, `leftTruncLogLogisticQuantile`, `leftTruncLogLogisticCDFReal_quantile` |
| Sec. 2.1, Lemma 1 | Scaling Property (CDF, PDF, measure, random variables) | `leftTruncLogLogisticCDFReal_scale`, `leftTruncLogLogisticPDFReal_scale`, `map_mul_leftTruncLogLogisticMeasure`, `hasLaw_mul_leftTruncLogLogisticMeasure` |
| Sec. 2.2, Eqs. (`eq:pdf_trunc_lambda`)–(`eq:beta_new`) | Reparametrized PDF, $\ln L_{LT}$, partial scores | `leftTruncLogLogisticLambdaPDFReal`, `logLikLT`, `mleScoreLambda`, `mleScoreBeta`, `hasDerivAt_logLikLT_lambda`, `hasDerivAt_logLikLT_beta` |
| Sec. 2.3, Eqs. (`eq:objective`)–(`eq:beta0`) | Objective $\varphi(\lambda, \beta)$ at $x_L = 1$, $S$, $\beta_0$ | `objectivePhi`, `objectivePhi_eq_logLikLT_add`, `sampleLogSum`, `betaZero` |
| Sec. 2.3 & 5.1, `thm:Lambda` (1)–(2), `eq:varphi_lambda_is_0` | Auxiliary mean $q(\beta)$ and unique critical threshold $\beta_C$ | `sampleInvPowerMean`, `existsUnique_betaCrit`, `betaCrit`, `sampleInvPowerMean_betaCrit`, `betaCrit_lt_iff` |
| Sec. 2.3, Theorem `thm:exist` (1) | Global interior MLE when $\beta_C < \beta_0$ (distinct sample) | `exists_global_max_objectivePhi_of_betaCrit_lt_betaZero` |
| Sec. 2.3, Theorem `thm:exist` (2) | Strict global & local boundary maximum $(0, \beta_0)$ when $\beta_0 \le \beta_C$ | `objectivePhi_strict_global_max_zero_betaZero_of_le_betaCrit`, `exists_local_max_zero_betaZero_of_le_betaCrit` |
| Sec. 2.3, Theorem `thm:profile` (1), `eq:min_lambda` | Unique critical $\lambda = \Lambda(\beta)$ and negative 2nd deriv for $\beta > \beta_C$ | `deriv_objectivePhi_lambda_eq_zero_iff`, `second_deriv_objectivePhi_lambda_profileLambda_lt_zero`, `objectivePhi_lt_profileLambda_of_ne_of_betaCrit_lt` |
| Sec. 2.3, Theorem `thm:profile` (2) | Boundary optimality at $\lambda = 0$ for $\beta \le \beta_C$ (**Case 1 repair**) | `derivWithin_objectivePhi_zero_neg_example`, `clearedMleScore_eq_zero_iff_of_le_betaCrit`, `strictAntiOn_objectivePhi_lambda_of_le_betaCrit` |
| Sec. 2.3, `eq:profilelikelihood` & `eq:master` | Profile likelihood $\tilde{\varphi}(\beta)$ and profile score | `profilePhi`, `profileScoreBeta`, `hasDerivAt_profilePhi_of_ne_betaCrit`, `mle_solution_iff_profileScoreBeta_eq_zero` |
| Sec. 2.3, Corollary `thm:master` (1)–(2), `eq:Pareto_beta0` | Necessary & sufficient condition $\beta_C < \beta_0$ and Pareto degeneration | `exists_mle_solution_iff_betaCrit_lt_betaZero`, `not_exists_mle_solution_iff_betaZero_le_betaCrit`, `pareto_degeneration_of_betaZero_le_betaCrit` |
| Sec. 2.3, Theorem `thm:identical` (1)–(3) | Equal-observations regime: explicit $\beta_0, \beta_C, \Lambda$, monotone $\tilde{\varphi}$, non-existence | `betaZero_of_identical`, `betaCrit_of_identical`, `profileLambda_of_identical`, `strictMonoOn_profilePhi_of_identical`, `not_exists_mle_solution_of_identical`, `identicalSample_summary` |
| Sec. 3.1, Eq. (`eq:KS`) | Kolmogorov–Smirnov statistic (**Case 1 repair**) | `ksStatLiteral`, `ksStatOrder`, `ksStatScaled`, `kolmogorovSmirnovDist_empirical_eq_ksStatOrder`, `ksStatScaled_scale`, `ksStatLiteral_second_branch_neg_example`, `ksStatLiteral_lt_kolmogorovSmirnovDist_example` |
| Sec. 3.1, Eq. (`eq:AD`) | Anderson–Darling statistic and scaling invariance | `andersonDarlingStat`, `andersonDarlingStat_log_arg_pos`, `andersonDarlingStat_scale` |
| Sec. 3.2, `eq:interpol`, `tab:theta` | Truncation percentage $p$ and critical-value regression | `truncationPct`, `truncationPct_eq_cdf`, `InterpolCoeffs`, `gofCriticalInterpol`, `adCoeffs85`–`adCoeffs99`, `ksCoeffs85`–`ksCoeffs99` |
| Sec. 4.1, scale recovery | Original scale $\hat{\alpha} = \hat{\lambda}^{1/\hat{\beta}}$ | `scaleFromLambda`, `scaleFromLambda_rpow`, `scaleFromLambda_rpow_inv` |
| Sec. 4.1, Lemma `thm:asympt` | Boundary expansion of $\varphi(\lambda, \beta)$ at $\lambda = 0^+$ | `objectivePhi_zero_eq_sum`, `hasDerivWithinAt_objectivePhi_lambda_zero`, `exists_lambda_asympt_bound`, `objectivePhi_sub_zero_isBigO_sq` |
| App. `sec:ineq2`, Propositions `thm:trivial`, `thm:Jensen` | Auxiliary absolute-value and convexity bounds | `le_neg_mul_abs_of_le_mul_of_le_neg_mul`, `convexOn_log_one_add_exp`, `mean_le_log_one_add_exp_mean`, `log_one_add_exp_mean_le_mean_log_one_add_exp` |
| Sec. 4.1 & App. `sec:ineq2`, Lemma `thm:bounds` (1)–(3) | Coercivity outside compact box $[\beta_1, \beta_2] \times [0, \lambda_1]$ | `exists_beta_low_bound_objectivePhi`, `exists_beta_high_bound_objectivePhi`, `exists_lam_high_bound_objectivePhi`, `exists_compact_box_objectivePhi_lt` |
| Sec. 5.1, Lemma `thm:Lambda` (3)–(5), `eq:aux_funct_poly` | Existence/uniqueness of $\Lambda(\beta)$, continuity, Ostrowski root continuity | `eq_zero_of_lambdaRHSRational_eq_of_le_betaCrit`, `existsUnique_pos_lambdaRHSRational_eq_of_betaCrit_lt`, `profileLambda`, `continuousAt_profileLambda_joint`, `continuousOn_profileLambda`, `clearedMlePoly`, `eventually_rel_roots_clearedMlePoly_sample`, `eventually_rel_roots_clearedMlePoly_beta` |
| Sec. 5.1, Unlabelled Lemma (`eq:secondorder`) | Simple root multiplicity $1$ and real analyticity on $(\beta_C, \infty)$ | `clearedMlePoly_deriv_profileLambda_lt_zero`, `rootMultiplicity_clearedMlePoly_profileLambda`, `second_order_profileLambda_pos`, `analyticOnNhd_profileLambda` |
| Sec. 5.2, Lemma `thm:Pareto` (1)–(2) | $L^1(\mathbb{R})$ convergence to `paretoPDFReal` and limiting MLEs | `paretoPDFReal_eq_formula`, `leftTruncLogLogisticPDFReal_le_two_mul_paretoPDFReal`, `tendsto_integral_abs_sub_paretoPDFReal`, `tendsto_integral_abs_sub_paretoPDFReal_lambda`, `tendsto_mleScoreLambda_right_zero`, `tendsto_mleScoreBeta_right_zero`, `pareto_mle_limit_iff` |
| Non-vacuity witnesses | Concrete samples inhabiting both regimes | `exists_sample_betaCrit_lt_betaZero`, `exists_sample_betaZero_le_betaCrit` |

---

## Proof-Formalization Notes

- **Case 1 formalization notes**: Two minor source discrepancies (`thm:profile` (2) boundary derivative for $0 < \beta < \beta_C$, and the second-branch sign reversal $\frac{i-1}{N} - F(X_i)$ vs. $F(X_i) - \frac{i-1}{N}$ in Eq. `eq:KS`) are witnessed by counterexamples satisfying all standing and local paper hypotheses and amended; see [Formalization Notes](#formalization-notes).
- **Tacit order-statistic convention**: Both Eq. (`eq:KS`) and Eq. (`eq:AD`) tacitly index the sample in non-decreasing order $X_0 \le \dots \le X_{N-1}$; `kolmogorovSmirnovDist_empirical_eq_ksStatOrder` makes this explicit via `Monotone X` (and `ksStatOrder_unsorted_ne_example` notes why `Monotone X` cannot be dropped from the API statement).
- **Tighter formal hypotheses**: In `thm:Lambda`, `thm:profile`, and the boundary statements of `thm:exist` (2) and `thm:master`, distinctness of observations is unnecessary and omitted where unused, while retained in `thm:exist` (1) and the bidirectional equivalences of `thm:master`.
- **Proof-argument refinements over the informal text**:
  - In Lemma `thm:bounds` (2) (line 1485), the source's covering choice $\varepsilon_0 = s_{i_0} - S/N$ omits the gap $[S/N, s_{i_0}]$; `ExistenceBounds.lean` splits at the midpoint $\varepsilon_1 = (s_{i_0} - S/N)/2 > 0$.
  - In Lemma `thm:Lambda` Case III (lines 893–907), the second-derivative check at $\lambda = 0$ only controls a neighborhood of $0$; `ProfileLambda.lean` establishes the strict inequality globally on $(0, \infty)$ via `strictMonoOn_lambdaDerivRatio`.
  - In the unlabelled Lemma (lines 958–983), `ProfileLambda.lean` differentiates $p = (k - \ell) g$ directly by the product rule, establishing $p'(\Lambda) < 0$ cleanly.
  - In Theorem `thm:exist` (2) (lines 684–691), the boundary local argument at $\beta_0 = \beta_C$ is superseded by proving global strict negativity `profileScoreBeta < 0` on $(\beta_C, \infty)$ (`profileScoreBeta_neg_of_le_betaCrit`), yielding global strict optimality at $(0, \beta_0)$.
  - In Theorem `thm:identical` (line 1121), the derivative $\frac{\mathrm{d}}{\mathrm{d}\beta}\tilde{\varphi}(\beta)$ in the informal proof omits a factor of $N$, which is restored in `profileScoreBeta_of_betaCrit_lt_of_identical`.
