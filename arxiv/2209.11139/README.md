# Extensions of True Skewness for Unimodal Distributions (`arXiv:2209.11139v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yevgeniy Kovchegov, Alex Negrón, Clarice Pertel, and Christopher Wang,
*Extensions of True Skewness for Unimodal Distributions* (`arXiv:2209.11139v1`,
`SkewnessJournalARXIV.tex`), under namespace `Papers.arxiv_2209_11139`
and root barrel module `Papers/arxiv_2209_11139.lean`.

## Formalization Notes

This section records the compiled statement discrepancies identified during the Lean 4 formalization
of Yevgeniy Kovchegov, Alex Negrón, Clarice Pertel, and Christopher Wang, *Extensions of True
Skewness for Unimodal Distributions*, `arXiv:2209.11139v1`
(`SkewnessJournalARXIV.tex`). Every discrepancy below is a local,
repairable statement or proof-step discrepancy: each literal discrepancy is witnessed by a
formally verified counterexample on genuine probability measures under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), and every corresponding result is proved in sharp
amended form in `Papers/arxiv_2209_11139/`.

### 1. Moment-domain mismatch and empty-interior domain in Theorem 2.16 ($u(X)$)

- **Source location**: Theorem 2.16 (`SkewnessJournalARXIV.tex:417–421`) and its proof
  (`SkewnessJournalARXIV.tex:905`).
- **Note**:
  1. Line 905 states that for $Y = u(X)$, "$\mathcal{D}_X = \mathcal{D}_Y = [1, \infty)$." Even
     for the exponential-to-Pareto pushforward $Y = k e^X$ with $X \sim \mathrm{Exp}(\lambda)$ cited
     immediately after the theorem (line 423), $\mathcal{D}_X = [1, \infty)$ whereas
     $\mathcal{D}_Y = [1, 1 + \lambda)$.
  2. Moreover, on unbounded support $(L, \infty)$, a convex strictly increasing map $u$ can shrink
     $\mathcal{D}_{u(X)}$ to the singleton $\{1\}$ (so $\mathrm{int}(\mathcal{D}_{u(X)}) = \emptyset$),
     causing true positive skewness to fail vacuously under the paper's definition.
- **Formal counterexamples**:
  - `Papers.arxiv_2209_11139.pareto_domain_ne_exp_domain` (`RegularityErrata.lean`): for
    $X \sim \mathrm{Exp}(1)$ and $u(x) = e^x$ ($Y \sim \mathrm{Pareto}(1, 1)$), $2 \in \mathcal{D}_X$
    whereas $2 \notin \mathcal{D}_Y$ (`pMeanDomain_paretoMeasure` proves $\mathcal{D}_{\mathrm{Pareto}(k, \lambda)} = [1, 1 + \lambda)$).
  - `Papers.arxiv_2209_11139.expExp_counterexample_uX` (`RegularityErrata.lean`): for
    $X \sim \mathrm{Exp}(1)$ and the globally convex, strictly increasing map $u(x) = e^{e^x}$,
    $\mathcal{D}_{u(X)} = \{1\}$ has empty interior and `¬ IsTrulyPositivelySkewed (μ.map u) (Real.exp 1)`.
- **Formalization**: `Papers.arxiv_2209_11139.isTrulyPositivelySkewed_map_of_convexOn_Ioi`
  and its bounded-range and $(L, R)$-support companions in `ConvexTransform.lean` work directly on
  $\mathcal{D}_{u(X)}$ without assuming $\mathcal{D}_{u(X)} = \mathcal{D}_X$ or $[1, \infty)$,
  requiring `(interior (pMeanDomain (μ.map u))).Nonempty` (which holds automatically when
  `BddAbove (u '' I)` in `isTrulyPositivelySkewed_map_of_convexOn_Ioi_of_bddAbove` and on $(L, R)$
  when `BddAbove (u '' Ioo L R)` in `isTrulyPositivelySkewed_map_of_convexOn_Ioo_of_bddAbove`).

### 2. Empty-interior moment domains on $(L, \infty)$ in decreasing-density and inflection criteria

- **Source location**:
  - Propositions 1.11–1.12 (`SkewnessJournalARXIV.tex:246–256`)
  - Theorem 2.17 (`SkewnessJournalARXIV.tex:427–436`)
  - Corollary 2.18 (`SkewnessJournalARXIV.tex:438–442`)
- **Note**: On unbounded half-line support $(L, \infty)$, each result asserts that $X$ is
  truly positively skewed (which by Definition 1.3 requires $p \mapsto \nu_p$ to be strictly
  increasing on $\mathcal{D}_\mu$, and in this formalization requires
  `(interior (pMeanDomain μ)).Nonempty` so that monotonicity is non-vacuous) without assuming that
  $\mathcal{D}_\mu$ contains any $p > 1$. Heavy-tailed densities decaying like
  $x^{-1} (\log x)^{-2}$ satisfy all stated monotonicity, regularity, unimodality, inflection,
  log-derivative, and median hypotheses while having $\mathcal{D}_\mu = \{1\}$.
- **Formal counterexamples** (`InflectionErrata.lean`):
  - `Papers.arxiv_2209_11139.not_isTrulyPositivelySkewed_decHeavyMeasure`: `decHeavyMeasure` has
    strictly decreasing positive density $1 / ((x + e)(\log(x + e))^2)$ on $(0, \infty)$ and a
    unique median, yet $\mathcal{D}_\mu = \{1\}$.
  - `Papers.arxiv_2209_11139.counterexample_thm217`: `thm217Measure` (density proportional to
    $x^2 / ((x + e^4)^3 (\log(x + e^4))^2)\mathbf{1}_{(0,\infty)}(x)$) satisfies all regularity,
    unimodality, two-inflection-point ($0 < \theta_1 < \nu_0 < \theta_2$), log-derivative, and
    median inequalities of Theorem 2.17, yet $\mathcal{D}_\mu = \{1\}$.
  - `Papers.arxiv_2209_11139.counterexample_cor218`: `cor218Measure` (density proportional to
    $x / ((x + e^3)^2 (\log(x + e^3))^2)\mathbf{1}_{(0,\infty)}(x)$) satisfies all hypotheses of
    Corollary 2.18 with unique inflection point $\theta > \nu_0$ and $(\nu_0 + \theta)/2 < \nu_1$,
    yet $\mathcal{D}_\mu = \{1\}$.
- **Formalization**: `isTrulyPositivelySkewed_of_strictAntiOn_Ioi`,
  `isTrulyPositivelySkewed_of_antitoneOn_Ioi` (`DominanceCriteria.lean`),
  `isTrulyPositivelySkewed_of_two_inflectionPoints`,
  `isTrulyPositivelySkewed_of_two_inflectionPoints_relaxed`, and
  `isTrulyPositivelySkewed_of_one_inflectionPoint` (`InflectionCriteria.lean`) take
  `(interior (pMeanDomain μ)).Nonempty` explicitly; on bounded intervals $(L, R)$,
  $\mathcal{D}_\mu = [1, \infty)$ holds automatically (`isTrulyPositivelySkewed_of_strictAntiOn_Ioo`,
  `isTrulyPositivelySkewed_of_antitoneOn_Ioo`).

### 3. Moment-integrability and upper-endpoint boundary conditions in Proposition 2.2 ($C^1$ regularity of $\nu_p$)

- **Source location**: Proposition 2.2 (`SkewnessJournalARXIV.tex:282–284`) and its proof
  (`SkewnessJournalARXIV.tex:522–526`).
- **Note**:
  1. *Proof step (lines 522–526)*: The proof claims that
     $\mathbb{E}[(X - a)_+^{p-2}] + \mathbb{E}[(a - X)_+^{p-2}]$ is finite for all $a \in \mathbb{R}$
     and $p \in \mathcal{D}_\mu \cap (1, \infty)$ because $\mathbb{E}[|X|^{p-1}] < \infty$. For
     $1 < p \le 2$, the exponent $p - 2$ is non-positive, so local mass concentration at $a$ can make
     $\int |x - a|^{p-2}\,d\mu(x) = \infty$ even when $\mathcal{D}_\mu = [1, \infty)$.
  2. *Boundary of $\mathcal{D}_\mu$ (lines 282–284)*: The statement writes that $p \mapsto \nu_p$ is
     $C^1$ on $\mathcal{D}_\mu \cap (1, \infty)$. When $\mathcal{D}_\mu = [1, p_0]$ is closed at an
     upper endpoint $p_0 > 1$, the map $p \mapsto \nu_p$ need not be differentiable within
     $\mathcal{D}_\mu \cap (1, \infty)$ at $p_0$, even for a law with globally bounded density.
- **Formal counterexamples** (`RegularityErrata.lean`):
  - `Papers.arxiv_2209_11139.invSqrtMeasure_three_halves_counterexample`: for `invSqrtMeasure`
    with density $\frac{1}{2} x^{-1/2}\mathbf{1}_{(0,1)}(x)$, $3/2 \in \mathcal{D}_\mu \cap (1, \infty)$
    while $\int |x - 0|^{(3/2) - 2}\,d\mu(x) = \infty$.
  - `Papers.arxiv_2209_11139.tendsto_pMean_endpointLogMeasure_slope`,
    `Papers.arxiv_2209_11139.not_differentiableWithinAt_pMean_endpointLogMeasure_two`, and
    `Papers.arxiv_2209_11139.not_contDiffOn_pMean_endpointLogMeasure`: for `endpointLogMeasure`
    with density proportional to $x^{-2}(\log x)^{-2}\mathbf{1}_{(2,\infty)}(x)$, $\mathcal{D}_\mu = [1, 2]$
    and the left-hand difference quotient $(\nu_2 - \nu_p) / (2 - p) \to +\infty$ as $p \to 2^-$,
    so `pMean endpointLogMeasure` is neither differentiable within $\mathcal{D}_\mu \cap (1, \infty)$
    at $p = 2$ nor `ContDiffOn ℝ 1` on $\mathcal{D}_\mu \cap (1, \infty)$.
- **Formalization**: `Papers.arxiv_2209_11139.hasStrictDerivAt_pMean` and
  `Papers.arxiv_2209_11139.contDiffOn_pMean` (`Differentiability.lean`) prove strict
  differentiability and `ContDiffOn ℝ 1 (pMean μ) U` on any open set $U \subseteq (1, \infty)$ on
  which every $p \in U$ admits $\varepsilon > 0$ with $p + \varepsilon \in \mathcal{D}_\mu$ and
  `HasLocalBoundedDensity μ (pMean μ p)` (implied whenever $\mu$ has a density continuous at
  $\nu_p(\mu)$ via `hasLocalBoundedDensity_of_continuousAt`).

### 4. Cleared-denominator quadratic in the proof of Theorem 2.11 (Lévy distribution)

- **Source location**: Proof of Theorem 2.11 (`SkewnessJournalARXIV.tex:608–610`).
- **Note**: Clearing denominators in $R'_p(x) = 0$ on line 608 gives
  $$3(\nu_p - x)(\nu_p + x)^2 + 3(\nu_p + x)(\nu_p - x)^2 - (\nu_p + x)^2 - (\nu_p - x)^2 = 0,$$
  which simplifies to $2\bigl(-(3\nu_p + 1)x^2 + \nu_p^2(3\nu_p - 1)\bigr) = 0$, whereas line 610
  prints $(3\nu_p + 2)x^2 + \nu_p^2(3\nu_p - 2) = 0$ (which is strictly positive for all
  $\nu_p > 2/3$ and $x \in \mathbb{R}$, so it has no real roots at all). The true critical-point
  equation has a unique positive root in $(0, \nu_p)$ whenever $\nu_p > 1/3$ (and hence for
  $\nu_p > 2/3$), so Theorem 2.11 (`isTrulyPositivelySkewed_levyMeasure`) holds unconditionally as
  stated.
- **Formal verification** (`RegularityErrata.lean`):
  - `Papers.arxiv_2209_11139.levyProof_LHS_eq`: algebraic identity showing the numerator equals
    $2(-(3\nu + 1)x^2 + \nu^2(3\nu - 1))$.
  - `Papers.arxiv_2209_11139.levyProof_paper_quadratic_pos`: proof that the printed expression
    $(3\nu + 2)x^2 + \nu^2(3\nu - 2)$ is strictly positive for all $\nu > 2/3$ and $x \in \mathbb{R}$,
    with concrete mismatch witness at $\nu = 1, x = 1/2$.

## Source & Attribution

- **Title**: *Extensions of true skewness for unimodal distributions*
- **Author(s)**: Yevgeniy Kovchegov, Alex Negrón, Clarice Pertel, Christopher Wang
- **Copyright**: Copyright © 2022 Yevgeniy Kovchegov, Alex Negrón, Clarice Pertel, Christopher Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.11139 (`arXiv:2209.11139`); arXiv math.PR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Standing Conventions

- **Verification scope**: Every declaration in `Papers.arxiv_2209_11139` compiles with zero
  `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Formalization notes and repairs**: Four local statement or proof-step discrepancies in `arXiv:2209.11139v1`
  are documented in [Formalization Notes](#formalization-notes), each paired with a formal
  counterexample under standard Lean axioms and a sharp amended theorem.
- **Standing median-uniqueness convention ($p = 1$)**: For a measure $\mu$, `pMean μ 1` is defined
  via the lower $1/2$-quantile (`quantile μ (1 / 2)`), which equals the unique median whenever
  `HasUniqueMedian μ m` holds (`pMean_one_eq_of_hasUniqueMedian`). In Proposition 2.3,
  positive affine maps $c > 0$ preserve median uniqueness unconditionally
  (`pMean_map_affine_all`), while for negative scaling $c < 0$ at $p = 1$ the formalization makes
  the paper's standing unique-median hypothesis explicit (`pMean_map_affine_of_hasUniqueMedian`;
  equality holds unconditionally for all $c \in \mathbb{R}$ when $p > 1$ in `pMean_map_affine`).
  Similarly, Theorem 2.15 separates pointwise $p$-mean convergence for
  $p > 1$ (`tendsto_pMean_of_tendstoUniformly_cdf`) from $p = 1$ under `HasUniqueMedian` of the
  limit law (`tendsto_pMean_one_of_tendstoUniformly_cdf`).
- **Section 4 numerical computation and plots**:
  - In Section 4.1 (`ConvolutionExamples.lean`), the paper cites a numerical Mathematica calculation
    at $\lambda = 3 / 5$ ($\nu_1^Z \approx 1.786$, log-integral derivative $\approx -0.000699 < 0$).
    The formalization establishes analytically and rigorously that $\nu_1^Z = -2 + \sqrt{43 / 3}$
    (`pMean_one_stepSkewConv_three_fifths`) and $\nu_{51/50}^Z < \nu_1^Z$
    (`pMean_lt_pMean_one_stepSkewConv_three_fifths`), proving `not_isTrulyNonnegativelySkewed_stepSkewConv`
    and `not_isTrulyPositivelySkewedOnDomain_stepSkewConv`.
  - In Section 4.3 (`DiscreteAndMultivariate.lean`), the multivariate skew-normal distribution plots
    (`mvsn50.png`, `mvsn05.png`, `mvsn55.png`) show 2D isotropic skew-normal contours with
    $\boldsymbol{\tau}_p$ collinear with $\boldsymbol{\lambda}$. The formalization proves
    collinearity of both $\boldsymbol{\nu}_p - \mathbf{m}$
    (`multivariatePMean_multivariateSkewNormalMeasure_one_collinear`) and the unit tangent vector
    $\boldsymbol{\tau}_p$ (`multivariatePMeanTangent_multivariateSkewNormalMeasure_one_collinear`)
    for arbitrary finite-dimensional `EuclideanSpace ℝ ι` ($S = I$, $p > 1$), together with
    $\boldsymbol{\nu}_p = \mathbf{m}$ when $\boldsymbol{\lambda} = 0$
    (`multivariatePMean_multivariateSkewNormalMeasure_zero`).

## Canonical Shared Carriers Reused

- Real probability laws, CDFs, quantiles, variances, and densities: `MeasureTheory.Measure ℝ`,
  `ProbabilityTheory.cdf`, `ProbabilityTheory.variance`, `MeasureTheory.Measure.quantile`
  (`TauCeti.Probability.Quantile`), `TauCeti.Probability.Density`,
  `TauCeti.Probability.Cdf.Density`, `TauCeti.MeasureTheory.Measure.WithDensity`.
- Distribution families and special functions: `TauCeti.Probability.levyMeasure`,
  `TauCeti.Probability.chiSquaredMeasure`, `TauCeti.Probability.weibullMeasure`,
  `TauCeti.Probability.skewNormalMeasure`, `TauCeti.Probability.logLogisticMeasure`,
  `ProbabilityTheory.expMeasure`, `ProbabilityTheory.paretoMeasure`,
  `ProbabilityTheory.gaussianReal`, `ProbabilityTheory.millsRatio`
  (`PaperLib.Probability.GaussianTail.MillsRatio`), `TauCeti.Real.erf`, `TauCeti.Real.erfc`,
  `Real.erfInv` (`TauCeti.Analysis.SpecialFunctions.Erf`), `ProbabilityTheory.bernoulliMeasure`,
  `ProbabilityTheory.binomial`, `TauCeti.Probability.Distributions.Binomial.ConvolutionPower`.
- Real analysis and multivariate spaces: `PaperLib.Analysis.Real.DiniIntegral`,
  `EuclideanSpace ℝ ι`, `ProbabilityTheory.multivariateGaussian`,
  `TauCeti.Probability.multivariateGaussianPDFReal`, `TauCeti.Analysis.Matrix.Sqrt`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Defs.lean` | `pMeanDomain`, `pMeanBalance`, `pMean`, Fréchet $p$-mean equivalence, unique mode/median, true positive / negative / non-negative skewness, stochastic dominance, and Pearson skewness unification |
| `Properties.lean` | Propositions 2.1 (bounds), 2.3 (affine equivariance), 2.4 (bounded-support midpoint limit), and 2.5 (half-line divergence) |
| `Continuity.lean` | Right-continuity at $1^+$, `pMeanNumer`, interior continuity, and Lemma 2.10 (threshold bootstrap) |
| `Differentiability.lean` | `HasLocalBoundedDensity`, `hasStrictDerivAt_pMean`, and amended Proposition 2.2 ($C^1$ regularity of $\nu_p$) |
| `DominanceCriteria.lean` | Tail measures (Eq. (1.3)), Remark 1.9 (Eq. (1.4)), Theorem 1.7, Lemma 1.10, and Propositions 1.11–1.12 |
| `LogRatioCriterion.lean` | Single-crossing criteria for log-density ratios $R_p(x) = \log(f(\nu_p - x) / f(\nu_p + x))$ on $(0, \infty)$ and $\mathbb{R}$ |
| `LevyChiSquared.lean` | Theorems 2.11 (Lévy) and 2.12 (chi-squared), including Sen's median-mode inequality |
| `Weibull.lean` | Theorem 2.13 (Weibull) sharp threshold $k < 1/(1 - \log 2)$ and critical boundary limit |
| `SkewNormal.lean` | Sampford's Mills-ratio bound, $\psi''' > 0$, and Theorem 2.14 (skew-normal) |
| `WeakLimits.lean` | Theorem 2.15 (weak limits) preservation under uniform CDF convergence |
| `ConvexTransform.lean` | Theorem 2.16 ($u(X)$) with Pareto and $\mathrm{Weibull}(1/2)$ applications |
| `InflectionCriteria.lean` | Lemmas 3.1–3.5, Theorem 2.17, Corollary 2.18, and Remark 2.19 relaxations |
| `LogLogistic.lean` | Example 2.20 (log-logistic), exact inflection-point analysis and true positive skewness for $0 < \beta < 2$ |
| `InflectionErrata.lean` | Empty-interior moment-domain counterexamples for Propositions 1.11–1.12, Theorem 2.17, and Corollary 2.18 |
| `RegularityErrata.lean` | Joint non-vacuity check on `levyMeasure 0 1` and counterexamples for `## Formalization Notes` items 1, 3, and 4 |
| `ConvolutionExamples.lean` | Section 4.1 step-density self-convolution failure at $\lambda = 3/5$ and decreasing-linear density closure |
| `DiscreteAndMultivariate.lean` | Section 4.2 ($\mathrm{Bernoulli}(1/3)$ vs. $\mathrm{Binomial}(2, 1/3)$) and Section 4.3 multivariate skew-normal $p$-means and tangents |

## Source-to-Lean Correspondence

| Compiled TeX item | Primary Lean declaration(s) | Module |
|:--- |:--- |:--- |
| Sec 1, Def 1.1 (Eqs. (1.1)–(1.2)), Def 1.3, Rem 1.4 | `pMeanDomain`, `pMeanBalance`, `pMean`, `pMean_isUniqueMin_rpow`, `IsTrulyPositivelySkewed`, `IsTrulyNegativelySkewed` | `Defs.lean` |
| Sec 1, Pearson unification | `pearsonMomentSkewness`, `pearsonFirstSkewness`, `pearsonSecondSkewness`, `pearson_skewness_pos_of_isTrulyPositivelySkewed` | `Defs.lean` |
| Sec 1.1, Def 1.6 (stochastic dominance) | `IsStochasticDominance`, `IsStrictStochasticDominance` | `Defs.lean` |
| Sec 1.1, Eq. (1.3), Rem 1.9 (Eq. (1.4)) | `rightTailMeasure`, `leftTailMeasure`, `tailMeasures_isProbabilityMeasure`, `pMeanNumer_eq_tail_log_diff`, `deriv_pMean_pos_iff_tail_log_diff_pos` | `DominanceCriteria.lean` |
| Sec 1.1, Thm 1.7, Lem 1.10 | `deriv_pMean_pos_of_strictStochasticDominance`, `deriv_pMean_pos_of_single_crossing`, `deriv_pMean_pos_of_single_crossing_relaxed` | `DominanceCriteria.lean` |
| Sec 1.1, Prop 1.11–1.12 | `isTrulyPositivelySkewed_of_strictAntiOn_Ioo`, `isTrulyPositivelySkewed_of_strictAntiOn_Ioi`, `isTrulyPositivelySkewed_of_antitoneOn_Ioo`, `isTrulyPositivelySkewed_of_antitoneOn_Ioi` | `DominanceCriteria.lean` |
| Sec 2.1, Prop 2.1 | `pMean_mem_Ioo`, `lt_pMean_of_Ioi`, `pMean_lt_of_Iio` | `Properties.lean` |
| Sec 2.1, Prop 2.2 | `HasLocalBoundedDensity`, `hasStrictDerivAt_pMean`, `contDiffOn_pMean` | `Differentiability.lean` |
| Sec 2.1, Prop 2.3 | `pMean_map_affine`, `pMean_map_affine_all`, `pMean_map_affine_of_hasUniqueMedian`, `IsTrulyPositivelySkewed.map_affine`, `IsTrulyPositivelySkewed.map_neg` | `Properties.lean` |
| Sec 2.1, Prop 2.4 | `tendsto_pMean_midpoint` | `Properties.lean` |
| Sec 2.1, Prop 2.5 | `tendsto_pMean_atTop_halfline`, `not_isTrulyNegativelySkewedOnDomain_of_Ioi`, `tendsto_pMean_atBot_halfline`, `not_isTrulyPositivelySkewedOnDomain_of_Iio` | `Properties.lean` |
| Sec 2.2, Lem 2.10 | `strictMonoOn_pMeanDomain_of_gt_threshold`, `strictMonoOn_pMean_of_gt_threshold` | `Continuity.lean` |
| Sec 2.2, Thm 2.11 (Lévy) | `pMeanDomain_levyMeasure`, `isUniqueMode_levyPDFReal`, `pMean_one_levyMeasure_zero_one`, `isTrulyPositivelySkewed_levyMeasure` | `LevyChiSquared.lean` |
| Sec 2.2, Thm 2.12 (chi-squared) | `pMeanDomain_chiSquaredMeasure`, `chiSquaredMode`, `sub_two_lt_pMean_one_chiSquaredMeasure`, `isTrulyPositivelySkewed_chiSquaredMeasure` | `LevyChiSquared.lean` |
| Sec 2.2, Thm 2.13 (Weibull) & Sec 2.3 boundary | `isTrulyPositivelySkewed_weibullMeasure_iff`, `not_isTrulyNegativelySkewed_weibullMeasure`, `isTrulyNonnegativelySkewed_weibullMeasure_critical` | `Weibull.lean` |
| Sec 2.2, Thm 2.14 (skew-normal) | `millsRatio_lt_four_div_sqrt_add_three_mul`, `deriv3_logScaledGaussianCDF_pos`, `isTrulyPositivelySkewed_skewNormalMeasure_iff`, `isTrulyNegativelySkewed_skewNormalMeasure_iff`, `isTrulyNonnegativelySkewed_skewNormalMeasure_zero` | `SkewNormal.lean` |
| Sec 2.3, Thm 2.15 (weak limits) | `IsTrulyNonnegativelySkewed`, `tendsto_pMean_of_tendstoUniformly_cdf`, `tendsto_pMean_one_of_tendstoUniformly_cdf`, `isTrulyNonnegativelySkewed_of_tendstoUniformly_cdf`, `isTrulyPositivelySkewedOnDomain_of_deriv_gt_tendstoUniformly_cdf` | `Defs.lean`, `WeakLimits.lean` |
| Sec 2.4, Thm 2.16 (convex transform) | `isTrulyPositivelySkewed_map_of_convexOn_Ioi`, `isTrulyPositivelySkewed_map_of_convexOn_Ioo`, `isTrulyPositivelySkewed_paretoMeasure`, `isTrulyPositivelySkewed_weibullMeasure_half` | `ConvexTransform.lean` |
| Sec 2.4 & 3.5, Thm 2.17, Cor 2.18, Rem 2.19, Lem 3.1–3.5 | `HasExactInflectionPoints`, `crossingPoint`, `deriv_crossingPoint_same_sign_and_abs_gt`, `deriv_pMean_pos_of_slope_condition`, `isTrulyPositivelySkewed_of_two_inflectionPoints`, `isTrulyPositivelySkewed_of_two_inflectionPoints_relaxed`, `isTrulyPositivelySkewed_of_one_inflectionPoint` | `InflectionCriteria.lean` |
| Sec 2.4, Ex 2.20 (Log-logistic distribution) | `pMeanDomain_logLogisticMeasure`, `hasExactInflectionPoints_logLogisticPDFReal`, `isTrulyPositivelySkewed_logLogisticMeasure` | `LogLogistic.lean` |
| Sec 4.1 (step counterexample density, decreasing linear) | `isTrulyPositivelySkewed_stepSkewMeasure`, `pMean_lt_pMean_one_stepSkewConv_three_fifths`, `not_isTrulyNonnegativelySkewed_stepSkewConv`, `isTrulyPositivelySkewed_decreasingLinearMeasure`, `isTrulyPositivelySkewed_decreasingLinearMeasure_conv_self` | `ConvolutionExamples.lean` |
| Sec 4.2 (Discrete Bernoulli vs. Binomial) | `isTrulyPositivelySkewedOnDomain_bernoulli_third`, `bernoulli_conv_self_eq_binomial_two`, `pMean_binomial_two_third_one`, `pMean_binomial_two_third_two`, `not_isTrulyNonnegativelySkewed_binomial_two_third` | `DiscreteAndMultivariate.lean` |
| Sec 4.3 (multivariate $p$-mean, MVSN density, multivariate skew-normal plots) | `multivariatePMean`, `multivariatePMeanTangent`, `multivariateSkewNormalMeasure`, `multivariatePMean_multivariateSkewNormalMeasure_zero`, `multivariatePMean_multivariateSkewNormalMeasure_one_collinear`, `multivariatePMeanTangent_multivariateSkewNormalMeasure_one_collinear` | `DiscreteAndMultivariate.lean` |
