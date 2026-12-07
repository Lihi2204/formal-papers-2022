# Unsupervised Change Detection using DRE-CUSUM (`arXiv:2201.11678v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

- **Title**: *Unsupervised Change Detection using DRE-CUSUM*
- **Authors**: Sudarshan Adiga, Ravi Tandon
- **Source version**: `arXiv:2201.11678v1` (`main.tex`)

All mathematical results in this formalization are verified under standard Lean axioms. Four minor
notational, indexing, and proof-constant discrepancies in `arXiv:2201.11678v1` are recorded
below together with their compiling probability-space counterexamples and amended statements.

---

### 1. Cumulative-Sum Upper-Index Convention in Corollary 1 (`main.tex:222-228`)

#### Source statement
In Section II (`main.tex:141-142` and Proposition 1, `main.tex:200-220`), the single-change-point
time series $X_{[1:n]} = (x_1, \dots, x_n)$ has pre-change samples $x_1, \dots, x_{T^* - 1} \sim P_1$
and post-change samples $x_{T^*}, \dots, x_n \sim P_2$, and the DR-CUSUM statistic (`main.tex:158`,
Eq. (4)) is defined with inclusive upper index $t$:
$$S_{\mathrm{DR}}^{T_{\mathrm{split}}}(t) \triangleq \sum_{j = 1}^{t} \log\left(\frac{P_{\mathrm{left}}(x_j)}{P_{\mathrm{right}}(x_j)}\right), \qquad t \in \{1, \dots, n\}.$$
Corollary 1 (`main.tex:222-228`) states:
$$T^* = \operatorname*{arg\,max}_{t} \mathbb{E}\left[S_{\mathrm{DR}}^{T_{\mathrm{split}}}(t)\right] \quad \forall T_{\mathrm{split}}.$$

#### Note
Because the $T^*$-th observation $x_{T^*}$ already follows the post-change distribution $P_2$,
Proposition 1 shows that $\mathbb{E}[\log(P_{\mathrm{left}}(x_{T^*}) / P_{\mathrm{right}}(x_{T^*}))] < 0$
whenever $P_1 \ne P_2$ and $1 < T^* < n$. Consequently, for the inclusive sum
$S_{\mathrm{DR}}^{T_{\mathrm{split}}}(t) = \sum_{j = 1}^{t} \log(P_{\mathrm{left}}(x_j) / P_{\mathrm{right}}(x_j))$,
$$\mathbb{E}\left[S_{\mathrm{DR}}^{T_{\mathrm{split}}}(T^*)\right] - \mathbb{E}\left[S_{\mathrm{DR}}^{T_{\mathrm{split}}}(T^* - 1)\right] = \mathbb{E}_{x_{T^*} \sim P_2}\left[\log \frac{P_{\mathrm{left}}(x_{T^*})}{P_{\mathrm{right}}(x_{T^*})}\right] < 0,$$
so the unique maximizer over $t \in \{1, \dots, n\}$ is the last pre-change index $T^* - 1$ rather
than $T^*$. By contrast, the pre-index cumulative sum
$\sum_{j = 1}^{t - 1} \log(P_{\mathrm{left}}(x_j) / P_{\mathrm{right}}(x_j))$ over
$t \in \{1, \dots, n + 1\}$ — which matches the maximum-likelihood suffix convention in Eq. (3)
(`main.tex:147`) and the difference formulas in Appendix B Eq. (27) (`main.tex:756-762`) — attains
its strict unique maximum at $T^*$.

#### Counterexample and repaired Lean theorems
- **Counterexample (`Papers.arxiv_2201_11678.exists_counterexample_drCusumStat_argmax_eq_Tstar` in `Papers/arxiv_2201_11678/ExpectedSlope.lean`)**:
  On the product space of $n = 4$ independent `Bool` observations with $T^* = 3$,
  $T_{\mathrm{split}} = 2$, $P_1 = \mathrm{Ber}(1/4)$, and $P_2 = \mathrm{Ber}(3/4)$, all
  single-change-point, mutual absolute continuity, and finite-divergence assumptions hold while
  $\mathbb{E}[S_{\mathrm{DR}}^2(3)] < \mathbb{E}[S_{\mathrm{DR}}^2(2)]$.
- **Sharp amended theorems (`Papers/arxiv_2201_11678/ExpectedSlope.lean`)**:
  - `Papers.arxiv_2201_11678.expected_drCusumStat_lt_at_pred_changePoint`: for $P_1 \ne P_2$ and
    $1 < T^* < n$, $t \mapsto \mathbb{E}[S_{\mathrm{DR}}^{T_{\mathrm{split}}}(t)]$ on
    $\{1, \dots, n\}$ is strictly maximized at $T^* - 1$ for every $T_{\mathrm{split}}$.
  - `Papers.arxiv_2201_11678.expected_drCusumPreStat_lt_at_changePoint`: for $P_1 \ne P_2$ and
    $1 < T^* < n$, $t \mapsto \mathbb{E}[\sum_{j = 1}^{t - 1} \log(dP_{\mathrm{left}} / dP_{\mathrm{right}})(X_j)]$
    on $\{1, \dots, n + 1\}$ is strictly maximized at $T^*$ for every $T_{\mathrm{split}}$.
  - Note: Theorem 1 (`main.tex:266-281`) holds unmodified for the literal
    inclusive estimator $\hat{T}_{\mathrm{DR-CUSUM}} = \operatorname*{arg\,max}_{t \in \{1, \dots, n\}} S_{\mathrm{DR}}^{T_{\mathrm{split}}}(t)$
    with the exact published formula $\alpha = \frac{2 A^2}{C^2} \log\left(\frac{32}{3 \beta}\right)$,
    proved in `Papers.arxiv_2201_11678.drCusumEstimator_isAlphaBetaAccurate`
    (`Papers/arxiv_2201_11678/Accuracy.lean`).

---

### 2. Domain of $\alpha$ in Definition 2 (`main.tex:256-261`)

Definition 2 (`main.tex:257`) states "$(\alpha, \beta)$-accurate for a change point $T^*$ if for
$\alpha, \beta \in [0, 1]$ — $P[|\hat{T} - T^*| < \alpha] \ge 1 - \beta$." In Theorem 1
(`main.tex:266-281`), however, the error radius $\alpha = \frac{2 A^2}{C^2} \log\left(\frac{32}{3 \beta}\right)$
always satisfies $\alpha > 4 > 1$ because $C \le A$ and $\beta \in (0, 1)$. Accordingly,
`Papers.arxiv_2201_11678.IsAlphaBetaAccurate` (`Papers/arxiv_2201_11678/Defs.lean`) omits the
restrictive $\alpha \le 1$ clause so that integer-scale error radii $\alpha > 1$ satisfy the
predicate directly.

---

### 3. Appendix B Ottaviani-Hoeffding Peeling Constant vs. Ville Exponential Tilting (`main.tex:746-860`)

In Appendix B (`main.tex:746-763`), comparing $S_{\mathrm{DR}}^{T_{\mathrm{split}}}(t)$ against its
expected maximizer at $T^* - 1$ ensures pure pre-change ($j \le T^* - 1$) and post-change ($j \ge T^*$)
increments ($T^* - 1 - t \ge \alpha - 1$ on $\mathcal{R}^-$) while preserving $(e + 1)(3 \beta / 32) < \beta$.
In Eqs. (29)/(30) and (32) (`main.tex:794-821`), applying the Ottaviani-Hoeffding maximal inequality
with interval width $L = 2 A$, $m \le 2^i \alpha$, and $\lambda_1 = \lambda_2 = 2^{i - 2} \alpha \Delta$
yields exponent $-2^{i - 5} \alpha \Delta^2 / A^2$ (`dyadic_peeling_tail_bound_abs` in
`Papers/arxiv_2201_11678/Concentration.lean`) and radius prefactor $16 A^2 / C^2$
(`drCusumEstimator_isAlphaBetaAccurate_ottaviani_peeling` in `Papers/arxiv_2201_11678/Accuracy.lean`),
rather than $-2^{i - 2} \alpha \Delta^2 / A^2$. The exact published rate $\exp(-\alpha C^2 / (2 A^2))$
and prefactor $2 A^2 / C^2$ in Theorem 1 (`drCusumEstimator_isAlphaBetaAccurate`) are proved in Lean
via finite-horizon Ville exponential tilting (`measureReal_exists_sum_range_nonneg_le_exp_of_le` in
`Papers/arxiv_2201_11678/Concentration.lean`).

---

### 4. Transposed Expectation Measures in the Appendix C LSIF Objective (Eq. (42), `main.tex:973-975`)

#### Source statement
In Appendix C (`main.tex:970-975`), to estimate the density ratio
$w(x) = P_{\mathrm{left}}(x) / P_{\mathrm{right}}(x)$ by minimizing the squared loss between actual
and estimated density ratios (citing Kanamori, Hido, and Sugiyama 2009 and Nguyen, Wainwright, and
Jordan 2010), Eq. (42) writes the population Least Squares Importance Fitting (LSIF) objective as:
$$\min_{\hat{w}} \left(\mathbb{E}_{x \sim P_{\mathrm{left}}}[\hat{w}(x)^2] - 2\,\mathbb{E}_{x \sim P_{\mathrm{right}}}[\hat{w}(x)]\right).$$

#### Note
Expanding the $L^2(P_{\mathrm{right}})$ squared error against $w = dP_{\mathrm{left}} / dP_{\mathrm{right}}$ gives
$$\int \left(\hat{w}(x) - \frac{dP_{\mathrm{left}}}{dP_{\mathrm{right}}}(x)\right)^2 dP_{\mathrm{right}}(x) = \left(\mathbb{E}_{x \sim P_{\mathrm{right}}}[\hat{w}(x)^2] - 2\,\mathbb{E}_{x \sim P_{\mathrm{left}}}[\hat{w}(x)]\right) + \int \left(\frac{dP_{\mathrm{left}}}{dP_{\mathrm{right}}}(x)\right)^2 dP_{\mathrm{right}}(x).$$
In Eq. (42) (`main.tex:974`, and its empirical counterpart Eq. (44), `main.tex:990`), the subscripts
$P_{\mathrm{left}}$ and $P_{\mathrm{right}}$ are transposed, so the written objective instead
minimizes $L^2(P_{\mathrm{left}})$ distance to the inverse density ratio
$dP_{\mathrm{right}} / dP_{\mathrm{left}}$.

#### Counterexample and repaired Lean theorems
- **Counterexample (`Papers.arxiv_2201_11678.exists_counterexample_lsifPaperObjective` in `Papers/arxiv_2201_11678/Generalizations.lean`)**:
  For $P_{\mathrm{left}} = \mathrm{Ber}(1/4)$ and $P_{\mathrm{right}} = \mathrm{Ber}(3/4)$ on `Bool`,
  the literal Eq. (42) functional (`lsifPaperObjective`) assigns a strictly smaller value to the
  inverse Radon-Nikodym derivative $(P_{\mathrm{right}}.\mathrm{rnDeriv}\, P_{\mathrm{left}})$ than
  to the target density ratio $(P_{\mathrm{left}}.\mathrm{rnDeriv}\, P_{\mathrm{right}})$.
- **Sharp amended theorems (`Papers/arxiv_2201_11678/Generalizations.lean`)**:
  - `Papers.arxiv_2201_11678.lsifTrueObjective_eq_sq_dist_sub`: proves the exact
    $L^2(P_{\mathrm{right}})$ squared-distance decomposition for
    $\mathrm{lsifTrueObjective}(P_{\mathrm{left}}, P_{\mathrm{right}}, \hat{w}) = \int \hat{w}^2\,dP_{\mathrm{right}} - 2 \int \hat{w}\,dP_{\mathrm{left}}$.
  - `Papers.arxiv_2201_11678.lsifTrueObjective_rnDeriv_le`: proves that the true Radon-Nikodym
    derivative $(P_{\mathrm{left}}.\mathrm{rnDeriv}\, P_{\mathrm{right}})$ minimizes
    `lsifTrueObjective` over all $\hat{w} \in L^2(P_{\mathrm{right}})$.

## Source & Attribution

- **Title**: *Unsupervised Change Detection using DRE-CUSUM*
- **Author(s)**: Sudarshan Adiga, Ravi Tandon
- **Copyright**: Copyright © 2022 Sudarshan Adiga, Ravi Tandon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.11678 (`arXiv:2201.11678v1`); arXiv cs.LG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Mathematical Scope

This directory formalizes the mathematical definitions, propositions, corollaries, theorems, and
proof arguments of **Adiga and Tandon (2022), `arXiv:2201.11678v1`** in Lean 4 inside
`namespace Papers.arxiv_2201_11678`.

All declarations are proved **under standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`) with zero external `megatheorem` axioms and zero open-conjecture hypotheses, stated
on canonical `Mathlib` probability measures (`MeasureTheory.Measure`,
`MeasureTheory.IsProbabilityMeasure`), Radon-Nikodym log-likelihood ratios (`MeasureTheory.llr`),
Kullback-Leibler divergences (`InformationTheory.klDiv`), and mutual-independence predicates
(`ProbabilityTheory.iIndepFun`).

### Formalized mathematical scope vs. empirical sections
- **Sections I–II and Appendices A–C (formalized)**:
  - Conventional oracle CUSUM log-likelihood ratio drift (Eq. (1)) and maximum-likelihood suffix
    formulation (Eq. (3)).
  - Parametric convex mixture measures $P(\lambda) = \lambda P_1 + (1 - \lambda) P_2$ and weighted
    Kullback-Leibler divergence combinations $f_1(\gamma, \lambda), f_2(\gamma, \lambda)$
    (Definition 1), together with split mixing ratios $\alpha_1, \alpha_2$ and split distributions
    $P_{\mathrm{left}}, P_{\mathrm{right}}$.
  - Exact pre- and post-change expected log-ratio identities for $P_{\mathrm{left}} / P_{\mathrm{right}}$
    across both $T_{\mathrm{split}} \le T^*$ and $T_{\mathrm{split}} \ge T^*$ (Proposition 1 and
    Appendix A proof) and strict slope-change signs (Eqs. (2) and (21)).
  - Piecewise-linear expectation formulas for $S_{\mathrm{DR}}^{T_{\mathrm{split}}}(t)$ and its
    pre-index counterpart, together with a Bernoulli counterexample and sharp amended forms of
    Corollary 1 (see `## Formalization Notes`).
  - $(\alpha, \beta)$-accuracy (Definition 2), Ottaviani-Hoeffding maximal inequalities and dyadic
    peeling bounds (Appendix B Eqs. (29)/(30)), finite-horizon exponential-tilting Ville maximal bounds,
    Theorem 1 (`main.tex:266-281`) proving $(\alpha, \beta)$-accuracy of
    $\hat{T}_{\mathrm{DR-CUSUM}}$ with the exact radius
    $\alpha = \frac{2 A^2}{C^2} \log\left(\frac{32}{3 \beta}\right)$, strict antitonicity of
    $\alpha$ in the minimum drift $C$ (Remark 1), and a concrete intended-domain product-measure
    witness with $0 < \alpha < \min(T^*, n - T^*)$.
  - Plug-in DRE-CUSUM perturbation and pure-split characterization (Section II.A), multiple-change-point
    segment drift $\Delta_j = D_{\mathrm{KL}}(P_j \Vert P_{\mathrm{right}}) - D_{\mathrm{KL}}(P_j \Vert P_{\mathrm{left}})$
    and symmetric-split failure-mode analysis (Section II.B), and population KLIEP and LSIF
    variational identities (Appendix C, with a counterexample and repair for the transposed
    subscripts in Eq. (42); see `## Formalization Notes`).
- **Section III and Appendix D (empirical experiments)**:
  - Neural-network training runs, synthetic Gaussian plots, accelerometer benchmarks (HASC,
    USC-HAD), and video event-detection tables (2012-Dataset) are empirical evaluations rather than
    mathematical theorems and are outside formal theorem scope.

---

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2201_11678.lean` | Top-level umbrella exporting all modules for `arXiv:2201.11678v1`. |
| `Papers/arxiv_2201_11678/Mixture.lean` | Definition 1 (`parametricMixture`, `weightedKLDiv₁`, `weightedKLDiv₂`, `weightedKLDiv`), split ratios `splitAlpha₁`, `splitAlpha₂`, split measures `leftSplitMeasure`, `rightSplitMeasure`, `minExpectedDrift`, and `accuracyRadius`. |
| `Papers/arxiv_2201_11678/Defs.lean` | Single-change-point process `HasSingleChangePoint`, oracle `cusumStat` and `mlLogLikelihoodSum`, `drCusumStat`, `drCusumPreStat`, canonical measurable `drCusumEstimator` (`IsDRCusumMaximizer`), Definition 2 (`IsAlphaBetaAccurate`), and plug-in `dreCusumStat` / `dreCusumEstimator`. |
| `Papers/arxiv_2201_11678/ExpectedSlope.lean` | Eq. (1) oracle drift, ML equivalence at $T_{\mathrm{split}} = T^*$, Proposition 1 (`integral_llr_split_*`) & Appendix A mixture-decomposition identities, Eqs. (2) & (21) slope signs, Corollary 1 counterexample (`exists_counterexample_drCusumStat_argmax_eq_Tstar`) & sharp repaired maximizer theorems (`expected_drCusumStat_lt_at_pred_changePoint`, `expected_drCusumPreStat_lt_at_changePoint`), and continuous Gaussian witness (`exists_gaussian_changePoint_slope_change`). |
| `Papers/arxiv_2201_11678/Concentration.lean` | Bounded-interval Hoeffding tail bound, Cummings et al. Ottaviani-Hoeffding maximal inequality (`measureReal_exists_abs_sum_range_gt_le_ottaviani_hoeffding`), dyadic geometric-series & peeling bounds (`dyadic_peeling_tail_bound_abs`), and finite-horizon Ville tilted maximal inequality (`measureReal_exists_sum_range_nonneg_le_exp_of_le`). |
| `Papers/arxiv_2201_11678/Accuracy.lean` | Drift bounds `0 < minExpectedDrift ≤ A`, error region decomposition `errorRegion = leftErrorRegion ∪ rightErrorRegion`, Theorem 1 (`drCusumEstimator_isAlphaBetaAccurate`, `isAlphaBetaAccurate_of_isDRCusumMaximizer`), Ottaviani-peeling accuracy corollary, Remark 1 (`accuracyRadius_strictAntiOn_drift`), and non-degenerate intended-domain non-vacuity witness (`exists_intended_domain_drCusum_accuracy`). |
| `Papers/arxiv_2201_11678/Generalizations.lean` | Section II.A plug-in DRE-CUSUM perturbation & pure-split characterization, Section II.B `HasMultipleChangePoints`, `segmentExpectedDrift` (`integral_llr_eq_segmentExpectedDrift`), and symmetric-split failure/recovery witness, plus Appendix C KLIEP (`toReal_klDiv_kliepEstimatedMeasure`) and LSIF (`lsifTrueObjective_eq_sq_dist_sub`, `exists_counterexample_lsifPaperObjective`). |
| `## Formalization Notes` | Documentation of the Corollary 1 upper-index discrepancy (`main.tex:222-228`), Definition 2 $\alpha$ domain clarification (`main.tex:257`), Appendix B Ottaviani vs. Ville proof-constant note (`main.tex:746-860`), and Appendix C Eq. (42) transposed-measure discrepancy (`main.tex:974`). |
