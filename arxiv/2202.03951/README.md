# On Sibson's $\alpha$-Mutual Information (`arXiv:2202.03951v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of all compiled definitions, lemmas, propositions, theorems, examples, counterexamples, and corollaries from *On Sibson's $\alpha$-Mutual Information* (`arXiv:2202.03951v1`).

## Formalization Notes

The notes below record verified statement discrepancies observed while formalizing Amedeo Roberto Esposito, Adrien Vandenbroucque, and Michael Gastpar, *"On Sibson's $\alpha$-Mutual Information"* (`arXiv:2202.03951v1`, `conference_041818.tex`), together with Lean 4 counterexamples under all standing assumptions and the amended theorems proved in `Papers.arxiv_2202_03951`.

### 1. Binary Erasure Channel ($\alpha < 0$) — Example 2, Equations (34)–(35)

- **Source location**: `conference_041818.tex:341-345` (Example 2), Equations (34)–(35).
- **Source statement**: For $X \sim \mathrm{Ber}(1/2)$ passed through a binary erasure channel with erasure probability $\delta$ and $\alpha < 0$, the source writes
  $$I_\alpha(X, Y) = -\frac{\alpha}{\alpha - 1}\log_2\left(\delta + (1 - \delta)2^{\frac{\alpha - 1}{\alpha}}\right), \qquad I_\alpha(Y, X) = -\frac{1}{\alpha - 1}\log_2\left(\delta + (1 - \delta)2^{\alpha - 1}\right).$$
- **Note**: Equations (34)–(35) negate Verdú's positive-order ($\alpha > 0$) binary erasure channel expressions without accounting for the extended-real convention $0^\alpha = +\infty$ ($\alpha < 0$) on the zero-probability channel transitions $P_{Y|X=0}(1) = P_{Y|X=1}(0) = 0$. Under Definition 3 (`negSibsonMI`), any candidate output law $Q_Y$ placing positive mass on $0$ or $1$ gives $P_{XY} \ll P_X \times Q_Y$ failing in the reverse direction ($P_X \times Q_Y \not\ll P_{XY}$), forcing $D_\alpha(P_{XY} \Vert P_X \times Q_Y) = -\infty$; thus only the point mass $Q_Y^\star = \delta_e$ avoids $-\infty$, and in the reverse direction $(Y, X)$ every $Q_X \in \mathcal{P}(\{0, 1\})$ puts positive mass on at least one of $0$ or $1$, making $D_\alpha(P_{YX} \Vert P_Y \times Q_X) = -\infty$ identically. Moreover, the unadjusted expressions (34)–(35) take strictly negative values for $\alpha < 0$ and $0 < \delta < 1$, contradicting non-negativity (`Theorem 3, Property 1`).
- **Lean 4 counterexample**: [`bec_unadjusted_formula_neg_counterexample`](Papers/arxiv_2202_03951/Examples.lean) instantiates $\delta = 1/2$ and $\alpha = -1$, proving that Equations (34)–(35) evaluate to $-\frac{1}{2}\log_2(5/2) < 0$ and $\frac{1}{2}\log_2(5/8) < 0$, whereas `negSibsonMI (-1) (becJointMeasure (1 / 2)) = ENNReal.ofReal (2⁻¹ * Real.log 2) > 0`.
- **Amended formalized statements**: For all $\alpha < 0$ and $0 < \delta < 1$,
  - `negSibsonMI_becJointMeasure` (and base-$2$ `toReal_negSibsonMI_becJointMeasure_div_log_two`): $I_\alpha(X, Y) = -\frac{\alpha}{\alpha - 1}\log \delta > 0$.
  - `negSibsonMI_becJointMeasure_swap`: $I_\alpha(Y, X) = +\infty$.
  - `negSibsonMI_becJointMeasure_ne_swap`: $I_\alpha(X, Y) \ne I_\alpha(Y, X)$.
  - `posSibsonMI_becJointMeasure`, `posSibsonMI_becJointMeasure_swap`: exact positive-order ($\alpha > 0, \alpha \ne 1$) Verdú formulas matching the positive-order origin of Equations (34)–(35).

### 2. Inverted Conjugate Exponent $\beta$ — Corollaries 1 and 3

- **Source location**: `conference_041818.tex:373` (Corollary 1) and `conference_041818.tex:412` (Corollary 3).
- **Source statement**: Both corollaries cite the setting of Theorem 4 ($\frac{1}{\alpha} + \frac{1}{\beta} = 1$) while writing in prose `$\beta = \frac{\alpha - 1}{\alpha}$`.
- **Note**: Solving $\frac{1}{\alpha} + \frac{1}{\beta} = 1$ gives $\frac{1}{\beta} = 1 - \frac{1}{\alpha} = \frac{\alpha - 1}{\alpha}$, so the Hölder conjugate is $\beta = \frac{\alpha}{\alpha - 1}$ rather than its reciprocal $\frac{\alpha - 1}{\alpha}$. Table I (`conference_041818.tex:400`) and Equations (47), (53)–(54), and (56) use the correct exponent $\beta = \frac{\alpha}{\alpha - 1}$. Using $\beta_{\mathrm{inv}} = \frac{\alpha - 1}{\alpha}$ reverses the sign/magnitude of the $L^\beta$-mean factor and violates both inequalities even for independent binary variables.
- **Lean 4 counterexamples**:
  - [`corollary1_beta_inversion_counterexample`](Papers/arxiv_2202_03951/Bounds.lean): for independent uniform $X, Y \sim \mathrm{Ber}(1/2)$ ($I_{-1}(X, Y) = 0$) and strictly positive $f(\mathrm{false}, y) = 1$, $f(\mathrm{true}, y) = 4$, setting $\alpha = -1$ and $\beta_{\mathrm{inv}} = \frac{\alpha - 1}{\alpha} = 2$ gives $\mathrm{RHS} = \sqrt{17/2} > 5/2 = \mathbb{E}[f(X, Y)]$.
  - [`corollary3_beta_inversion_counterexample`](Papers/arxiv_2202_03951/Bounds.lean): on the same independent distribution ($I_2(X, Y) = 0$) and function $f$, setting $\alpha = 2$ and $\beta_{\mathrm{inv}} = \frac{\alpha - 1}{\alpha} = 1/2$ gives $\mathrm{RHS} = (3/2)^2 = 9/4 < 5/2 = \mathbb{E}[f(X, Y)]$.
- **Amended formalized statements**: `lintegral_joint_ge_essInf_mul_exp_realSibsonMI`, `lintegral_rv_ge_essInf_mul_exp_rvRealSibsonMI`, `lintegral_joint_le_essSup_mul_exp_posSibsonMI`, and `lintegral_rv_le_essSup_mul_exp_rvPosSibsonMI` all use the exact Hölder conjugate $\beta = \frac{\alpha}{\alpha - 1}$.

### 3. Stray Factor $\rho$ in $\alpha \to -\infty$ Bayesian Risk Bound — Corollary 4, Equation (55)

- **Source location**: `conference_041818.tex:432-436` (Corollary 4, Equation (55)).
- **Source statement**: Taking $\alpha \to -\infty$ in Equations (53)–(54), the source writes
  $$\mathbb{E}[\ell(W, \hat{W})] \ge \rho \exp\left(-\mathcal{L}^c(W \to X^n)\right) \mathrm{ess\,inf}_{P_{\hat{W}}} \mathbb{E}_{P_W}[\ell(W, \hat{W})].$$
- **Note**: The multiplicative symbol $\rho$ is unbound in Corollary 4 (the threshold parameter $\rho > 0$ is only introduced later in Corollary 5) and cannot be scaled arbitrarily: passing to the limit $\alpha \to -\infty$ ($\beta = \frac{\alpha}{\alpha - 1} \to 1$) in Equations (53)–(54) yields a leading coefficient of $1$ rather than $\rho$.
- **Lean 4 counterexample**: [`corollary4_stray_rho_counterexample`](Papers/arxiv_2202_03951/BayesianRisk.lean) takes a Dirac prior on `Bool`, an independent observation kernel, $\phi = \mathrm{id}$, constant positive loss $\ell \equiv 1$ (so $\mathcal{L}^c = 0$ and $\mathbb{E}[\ell] = 1$), and $\rho = 2$, showing that $\rho \exp(-\mathcal{L}^c)\mathrm{ess\,inf}_{P_{\hat{W}}}\mathbb{E}_{P_W}[\ell] = 2 > 1$.
- **Amended formalized statements**: `avgRisk_ge_exp_kernelMaximalCostLeakage` and `lintegral_detEstimator_ge_exp_kernelMaximalCostLeakage` prove the exact Equation (55) lower bound without the stray factor $\rho$.

### 4. Formalization Note on the Additive Gaussian Threshold — Example 3

- **Source location**: `conference_041818.tex:348-352` (`Example 3`).
- **Note**: Equation (36) (`line 348`) states $-\frac{1}{2}\log\left(1 + \alpha \frac{\sigma_X^2}{\sigma_N^2}\right)$ under the strict open interval $-\frac{\sigma_N^2}{\sigma_X^2} < \alpha < 0$, which is proved verbatim in `rvNegSibsonMI_gaussian_add`. Line 352 writes in prose that the expression holds "only if $|\alpha| \le \frac{\sigma_N^2}{\sigma_X^2}$"; at the boundary $\alpha = -\frac{\sigma_N^2}{\sigma_X^2}$ (and for all $\alpha \le -\frac{\sigma_N^2}{\sigma_X^2}$), `rvNegSibsonMI_gaussian_add_of_le` proves $I_\alpha(X, X + N) = +\infty$ (consistent with $-\frac{1}{2}\log 0 = +\infty$ in $[0, \infty]$ while lying outside the finite Gaussian normalizability regime).

## Source & Attribution

- **Title**: *On Sibson's $\alpha$-Mutual Information*
- **Author(s)**: Amedeo Roberto Esposito, Adrien Vandenbroucque, Michael Gastpar
- **Copyright**: Copyright © 2022 Amedeo Roberto Esposito, Adrien Vandenbroucque, Michael Gastpar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.03951 (`arXiv:2202.03951v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results in [`Papers/arxiv_2202_03951.lean`](Papers/arxiv_2202_03951/) and its seven submodules are proved **entirely under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` placeholders, zero extra axioms, and zero unproved hypotheses. Every definition and theorem is stated over canonical `Mathlib` and `PaperLib` carriers (extended-real/Rényi divergences `renyiDiv`, `negRenyiDiv`, `extRenyiDiv`, `maxDiv`, `klDiv`, Sibson mutual information `sibsonMutualInfo`, Reverse Hölder and Reverse Minkowski inequalities, Markov kernels `ProbabilityTheory.Kernel`, and Bayesian risk `ProbabilityTheory.avgRisk` / `ProbabilityTheory.bayesRisk`).

Three localized statement discrepancies verified in `conference_041818.tex` (`arXiv:2202.03951v1`)—the unadjusted negative-order binary erasure channel formulas in Example 2 (Equations (34)–(35)), the inverted prose exponent $\beta = (\alpha - 1)/\alpha$ in Corollaries 1 and 3, and the stray $\rho$ factor in Corollary 4 Equation (55)—are documented with compiling Lean 4 counterexamples and proved repairs in `## Formalization Notes`. Table I (`conference_041818.tex:390-409`) compares the regimes $\alpha < 0$, $0 < \alpha < 1$, and $\alpha > 1$ from Corollaries 1–3, each formalized individually.

## Module Map

| Module | Coverage | Key Declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2202_03951/Defs.lean) | Joint laws, Sibson info radius, $I_\alpha$ ($\alpha \ge 0$, $\alpha < 0$, $\alpha \in \mathbb{R}$, $\alpha = -\infty$), $\mathcal{L}$, $\mathcal{L}^c$, Markov chains | `jointLaw`, `sibsonInfoRadius`, `posSibsonMI`, `negSibsonMI`, `negSibsonMutualInfo`, `realSibsonMI`, `maximalLeakage`, `negInftySibsonMI`, `maximalCostLeakage`, `IsMarkovTriple` |
| [`Background.lean`](Papers/arxiv_2202_03951/Background.lean) | Section II: Rényi divergence background, info radius equivalence, maximal leakage, Prop. 1, Thm. 39, Lemma 1, Counterexample 1 | `hellingerIntegral_eq_lintegral_rnDeriv_mul_of_pos`, `sibsonInfoRadius_eq_posSibsonMI`, `maximalLeakage_eq_lintegral_finite`, `negRenyiDiv_properties_of_neg`, `extRenyiDiv_monotone_order`, `extRenyiDiv_skew_symmetry`, `negRenyiDiv_counterexample1_lt` |
| [`ClosedForm.lean`](Papers/arxiv_2202_03951/ClosedForm.lean) | Section III: Theorem 1 closed form & tilted optimizer $Q_Y^\star$, Remark 3 discrete PMFs, Theorem 2 & Remark 4 ($I_{-\infty} = \mathcal{L}^c$) | `negSibsonPartition`, `negSibsonTiltedMeasure`, `negSibsonMI_eq_closedForm`, `rvNegSibsonMI_eq_closedForm`, `negSibsonMI_eq_sum_cond_fst_fintype`, `negInftySibsonMI_eq_fintype`, `tendsto_negSibsonMI_atBot_maximalCostLeakage_finite` |
| [`Properties.lean`](Papers/arxiv_2202_03951/Properties.lean) | Section IV, Theorem 3 (Properties 1–6) | `negSibsonMI_nonneg`, `negSibsonMI_eq_zero_iff`, `rvNegSibsonMI_eq_zero_iff_indepFun`, `exists_rvNegSibsonMI_ne_comm`, `negSibsonMI_anti`, `negSibsonMI_le_maximalCostLeakage`, `IsMarkovTriple.rvNegSibsonMI_le_min`, `le_exp_negSibsonMutualInfo_kernelMix`, `negSibsonMutualInfo_kernelMix_le` |
| [`Examples.lean`](Papers/arxiv_2202_03951/Examples.lean) | Section IV, Examples 1–3 (DSBS, BEC, additive Gaussian) | `negSibsonMI_dsbsMeasure`, `rvNegSibsonMI_dsbs_comm`, `negSibsonMI_becJointMeasure`, `negSibsonMI_becJointMeasure_swap`, `bec_unadjusted_formula_neg_counterexample`, `rvNegSibsonMI_gaussian_add`, `rvNegSibsonMI_gaussian_add_of_le` |
| [`Bounds.lean`](Papers/arxiv_2202_03951/Bounds.lean) | Section V: Theorem 4, Corollaries 1–3, limit & degeneracy remarks, $\beta$-inversion counterexamples | `lintegral_joint_ge_double_reverseHolder`, `lintegral_joint_ge_essInf_mul_exp_realSibsonMI`, `measure_joint_ge_essInf_rpow_mul_exp_negSibsonMI`, `measure_joint_ge_exp_sub_negSibsonMI`, `lintegral_joint_ge_essInf_mul_exp_maximalCostLeakage`, `lintegral_joint_le_essSup_mul_exp_posSibsonMI` |
| [`BayesianRisk.lean`](Papers/arxiv_2202_03951/BayesianRisk.lean) | Section VI: Bayesian risk, Corollaries 4–5, stray-$\rho$ counterexample, BSC non-vacuity | `detBayesRisk`, `bayesRisk_le_detBayesRisk`, `avgRisk_ge_exp_negSibsonMutualInfo`, `avgRisk_ge_exp_kernelMaximalCostLeakage`, `corollary4_stray_rho_counterexample`, `smallBallProb`, `bayesRisk_ge_smallBall_negSibsonMutualInfo`, `bayesRisk_ge_smallBall_kernelMaximalCostLeakage`, `bool_bsc_bayesianRisk_bounds_pos` |

Reusable library foundations added in `PaperLib`:
- `PaperLib.MeasureTheory.Integral.ReverseHolder`: extended nonnegative (`ℝ≥0∞`) and Bochner (`ℝ`) Reverse Hölder inequalities, double product Reverse Hölder, equality characterization, and `Fin 2` witnesses.
- `PaperLib.InformationTheory.Renyi.NegativeDivergence`: `negHellingerIntegral`, `negRenyiDiv`, `extRenyiDiv`, order duality, dominating-measure invariance, skew symmetry, non-positivity, concavity in the first argument, setwise upper semi-continuity, reverse data processing, Gaussian formulas, and non-concavity witness in the second argument.

## Source-to-Lean Correspondence

| Source (`conference_041818.tex`) | Lean Declarations (`Papers.arxiv_2202_03951`) | Notes |
|:--- |:--- |:--- |
| Sec. II, Def. 1 & Remark 1 (`L125-137`) | `exists_dominating_probabilityMeasure`, `hellingerIntegral_eq_lintegral_rnDeriv_mul_of_pos`, `renyiDiv_ofReal_eq_dominating`, `lintegral_rnDeriv_rpow_mul_congr_dominating`, `lintegral_rnDeriv_rpow_mul_eq_div_dP`, `lintegral_rnDeriv_rpow_mul_eq_div_dQ`, `renyiDiv_ofReal_eq_top_of_one_lt_of_not_ac`, `tendsto_renyiDiv_ofReal_nhdsGT_one_of_klDiv_top_or_lt_top` | Canonical `renyiDiv` & dominating measure invariance |
| Sec. II, Def. 2 & Eq. (3) (`L139-150`) | `sibsonInfoRadiusRaw`, `sibsonInfoRadius`, `sibsonInfoRadius_eq_posSibsonMI`, `sibsonInfoRadius_eq_posSibsonMI_normalized`, `posSibsonMI_one_compProd_eq_klDiv`, `tendsto_posSibsonMI_nhdsGT_one` | Information radius as special case of $I_\alpha$; $\alpha \downarrow 1$ limit |
| Sec. II, Maximal Leakage (`L151`) | `maximalLeakage`, `maximalLeakage_eq_fintype`, `maximalLeakage_eq_lintegral_finite`, `tendsto_posSibsonMI_atTop_maximalLeakage_finite` | $\lim_{\alpha\to\infty} I_\alpha = \mathcal{L}(X \to Y)$ |
| Sec. II, Prop. 1 (`L155-163`) | `negRenyiDiv_properties_of_neg`, `rv_negRenyiDiv_le_comp` | Non-positivity, left-concavity, setwise USC, reverse DPI |
| Sec. II, Van Erven–Harremoës Thm. 39 (`L185-187`) | `extRenyiDiv_monotone_order` | Monotonicity across $[-\infty, +\infty]$ |
| Sec. II, Lemma 1 (`L189-194`) | `extRenyiDiv_skew_symmetry`, `negRenyiDiv_skew_symmetry` | Global and negative-order skew symmetry |
| Sec. II, Counterexample 1 (`L196-198`) | `counterexample1Mu1`, `counterexample1Mu2`, `counterexample1Nu`, `negRenyiDiv_counterexample1_lt` | Non-concavity of $D_{-2}$ in second argument |
| Sec. III, Def. 3 & Remark 2 (`L202-211`) | `negSibsonMI`, `negSibsonMutualInfo`, `rvNegSibsonMI` | Defined via $-\sup_{Q_Y} D_\alpha(P_{XY}\Vert P_X \times Q_Y)$ |
| Sec. III, Thm. 1 (`L213-242`) | `negSibsonPartition`, `negSibsonTiltedMeasure`, `negRenyiDiv_le_closedForm`, `isProbabilityMeasure_negSibsonTiltedMeasure`, `negRenyiDiv_negSibsonTiltedMeasure_eq`, `negSibsonMI_eq_closedForm`, `rvNegSibsonMI_eq_closedForm` | Closed-form expression & tilted optimizer $Q_Y^\star$ |
| Sec. III, Remark 3 (`L243-251`) | `ac_prod_marginals_of_finite`, `negSibsonPartition_eq_sum_cond_fst_fintype`, `negSibsonPartition_eq_sum_cond_snd_fintype`, `negSibsonMI_eq_sum_cond_fst_fintype`, `negSibsonMI_eq_sum_cond_snd_fintype` | Discrete PMF identities |
| Sec. III, Thm. 2 & Remark 4 (`L252-273`) | `negInftySibsonMI_eq_maximalCostLeakage`, `negInftySibsonMI_eq_fintype`, `rvNegInftySibsonMI_eq_fintype`, `tendsto_negSibsonMI_atBot_finite`, `tendsto_negSibsonMI_atBot_maximalCostLeakage_finite`, `maximalCostLeakage_eq_fintype` | $I_{-\infty} = \lim_{\alpha \to -\infty} I_\alpha = \mathcal{L}^c$ |
| Sec. IV, Thm. 3(1) (`L279, L289-291`) | `negSibsonMI_nonneg`, `negSibsonMI_eq_zero_iff`, `negSibsonMutualInfo_eq_zero_iff`, `rvNegSibsonMI_eq_zero_iff_indepFun` | Non-negativity and independence iff $I_\alpha = 0$ |
| Sec. IV, Thm. 3(2) (`L280, L292`) | `exists_rvNegSibsonMI_ne_comm`, `exists_bool_negSibsonMI_swap_ne_lt_top` | Asymmetry $I_\alpha(X, Y) \ne I_\alpha(Y, X)$ |
| Sec. IV, Thm. 3(3)–(4) (`L281-282, L293-303`) | `negSibsonMI_anti`, `antitoneOn_negSibsonMI`, `negSibsonMI_le_maximalCostLeakage`, `rvNegSibsonMI_le_rvMaximalCostLeakage` | Order monotonicity for $\alpha < 0$ & bound by $\mathcal{L}^c$ |
| Sec. IV, Thm. 3(5) (`L283, L304-318`) | `negSibsonMutualInfo_comp_le_min`, `IsMarkovTriple.rvNegSibsonMI_le_min` | Data-processing inequality along Markov chains |
| Sec. IV, Thm. 3(6) (`L284, L319-322`) | `le_exp_negSibsonMutualInfo_kernelMix`, `negSibsonMutualInfo_kernelMix_le`, `negSibsonMutualInfo_kernelMix_le_of_countable` | Concavity of $\exp(-\frac{\alpha-1}{\alpha}I_\alpha)$ & convexity of $I_\alpha$ |
| Sec. IV, Example 1 (`L324-330`) | `binaryRenyiDiv`, `dsbsMeasure`, `jointLaw_eq_dsbsMeasure`, `negSibsonMI_dsbsMeasure`, `rvNegSibsonMI_dsbs_comm` | DSBS: $I_\alpha(X, Y) = I_\alpha(Y, X) = -d_\alpha(\delta \Vert 1/2)$ |
| Sec. IV, Example 2 (`L331-346`) | `becJointMeasure`, `negSibsonMI_becJointMeasure`, `negSibsonMI_becJointMeasure_swap`, `bec_unadjusted_formula_neg_counterexample`, `posSibsonMI_becJointMeasure`, `posSibsonMI_becJointMeasure_swap` | BEC: repaired $\alpha < 0$ formulas & counterexample (see `## Formalization Notes`) |
| Sec. IV, Example 3 (`L347-353`) | `rvNegSibsonMI_gaussian_add`, `rvNegSibsonMI_gaussian_add_of_le` | Additive Gaussian channel & critical threshold |
| Sec. V, Thm. 4 (`L355-370`) | `lintegral_joint_ge_double_reverseHolder`, `lintegral_rv_ge_double_reverseHolder`, `integral_rv_ge_double_reverseHolder` | Double Reverse Hölder lower bound |
| Sec. V, Cor. 1 & Remark (`L371-379`) | `lintegral_joint_ge_essInf_mul_exp_realSibsonMI`, `lintegral_rv_ge_essInf_mul_exp_rvRealSibsonMI`, `tendsto_rpow_lintegral_atBot_essInf`, `essInf_indicator_rpow_eq_zero_of_pos_lt_one`, `corollary1_beta_inversion_counterexample` | Unified $\alpha < 1$ bound ($\beta = \frac{\alpha}{\alpha-1}$; see `## Formalization Notes`) |
| Sec. V, Cor. 2 (`L379-389`) | `measure_joint_ge_essInf_rpow_mul_exp_negSibsonMI`, `measure_joint_ge_exp_sub_negSibsonMI`, `measure_joint_ge_iInf_rpow_mul_exp_negSibsonMI`, `measure_joint_ge_essInf_mul_exp_negInftySibsonMI`, `measure_joint_ge_essInf_mul_exp_maximalCostLeakage` | Event probability bounds for $\alpha < 0$ and $\alpha = -\infty$ |
| Sec. V, Cor. 3 (`L411-416`) | `lintegral_joint_le_essSup_mul_exp_posSibsonMI`, `lintegral_rv_le_essSup_mul_exp_rvPosSibsonMI`, `corollary3_beta_inversion_counterexample` | $\alpha > 1$ expectation upper bound ($\beta = \frac{\alpha}{\alpha-1}$; see `## Formalization Notes`) |
| Sec. VI, Eq. (52) & Cor. 4 (`L422-440`) | `detBayesRisk`, `bayesRisk_le_detBayesRisk`, `avgRisk_ge_exp_negSibsonMutualInfo`, `lintegral_detEstimator_ge_exp_negSibsonMutualInfo`, `avgRisk_ge_exp_kernelMaximalCostLeakage`, `corollary4_stray_rho_counterexample` | Estimator-dependent risk bounds & stray-$\rho$ fix (see `## Formalization Notes`) |
| Sec. VI, Cor. 5 & Witness (`L442-461`) | `smallBallProb`, `avgRisk_ge_smallBall_negSibsonMutualInfo`, `bayesRisk_ge_smallBall_negSibsonMutualInfo`, `detBayesRisk_ge_smallBall_negSibsonMutualInfo`, `bayesRisk_ge_smallBall_kernelMaximalCostLeakage`, `bool_bsc_bayesianRisk_bounds_pos` | Small-ball estimator-independent risk bounds & BSC witness |

## Verification

Build and check all modules under standard Lean axioms from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2202_03951
```
