# Complementary Romanovski–Routh Polynomials and Their Zeros

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Complementary Romanovski-Routh polynomials and their zeros* by Luana L. Silva Ribeiro, Alagacone Sri Ranga, and Yen Chi Lun (`arXiv:2212.02260v3`, 2022-12-05).

## Source & Attribution

- **Title**: *Complementary Romanovski-Routh polynomials and their zeros*
- **Author(s)**: Luana L. Silva Ribeiro, Alagacone Sri Ranga, Yen Chi Lun
- **Copyright**: Copyright © 2022 Luana L. Silva Ribeiro, Alagacone Sri Ranga, Yen Chi Lun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.02260 (`arXiv:2212.02260v3`, submitted 2022-12-05); arXiv math.CA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live strictly inside `namespace Papers.arxiv_2212_02260` with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Every compiled mathematical definition, lemma, theorem, and corollary in Sections 1–4 of `arXiv:2212.02260v3` is formalized. Numerical tables (Tables 1–2) and simulation plots (Figure 1) in Section 3 illustrate numerical experiments comparing bounds and contain no theorems or definitions. Four statement discrepancies identified in `arXiv:2212.02260v3`—in Theorem 2.1, Corollary 1 (Case III), Theorem 3.4, and Eq. (3.8)—are accompanied by compiling Lean counterexamples and sharp repaired theorems (with all downstream results proved) under `## Formalization Notes` below (while Corollary 1 Case I is proved both under the strict domain bound $\eta^2 < \lambda(1 - \lambda)$ where $f_n^{(\eta,\lambda)} > 0$ and in boundary-inclusive cross-multiplied form for $\eta^2 \le \lambda(1 - \lambda)$).

## Module Organization

| Module | Contents |
| :--- | :--- |
| [`Papers.arxiv_2212_02260`](Papers/arxiv_2212_02260/) | Umbrella module re-exporting all formalization leaves |
| [`Defs`](Papers/arxiv_2212_02260/Defs.lean) | $R_{II}$ recurrence coefficients, CRR and $k$-th associated CRR polynomials, ${}_2F_1$ identity, Hermitian generalized eigenvalue problem, second-order ODE |
| [`ZerosAndSturm`](Papers/arxiv_2212_02260/ZerosAndSturm.lean) | Ordered real simple zeros, interlacing, and Sturm–Liouville transformation on $(-\pi/2, \pi/2)$ |
| [`SturmConvexity`](Papers/arxiv_2212_02260/SturmConvexity.lean) | Sturm comparison (counterexample + repaired local forms), Convexity Theorem, and Dimitrov–Nikolov inequality |
| [`BoundsAndConvexity`](Papers/arxiv_2212_02260/BoundsAndConvexity.lean) | Extreme bounds ($n \ge 4$), zero convexity/concavity regimes, and angular spacing bounds (with boundary/equality refinements) |
| [`Density`](Papers/arxiv_2212_02260/Density.lean) | Density of CRR and $k$-th associated CRR zeros on $\mathbb{R}$ for $\lambda \ge 1$ |
| [`OpucRealization`](Papers/arxiv_2212_02260/OpucRealization.lean) | Minimal/maximal chain sequences, Bernstein–Szegő approximation, OPUC measure existence and uniqueness |
| [`Orthogonality`](Papers/arxiv_2212_02260/Orthogonality.lean) | Theorem 3.4 rational orthogonality, repaired Eq. (3.8), and counterexamples to printed formulas |
| [`ExplicitWeight`](Papers/arxiv_2212_02260/ExplicitWeight.lean) | Explicit $k = 0$ weight ($\lambda > 1/2$), total-mass normalization, Rodrigues formula, and $k = 0$ orthogonality |
| [`MeasureIdentification`](Papers/arxiv_2212_02260/MeasureIdentification.lean) | Arbitrary-measure Theorem 3.4 uniqueness, `crrLineMeasure 0 = crrMeasureZero`, and measure-level failure of the printed $n = 1$ Verblunsky formula |
| [`Asymptotics`](Papers/arxiv_2212_02260/Asymptotics.lean) | Hermite ($\lambda \to \infty$) and Laguerre ($\eta \to \infty$) polynomial expansions |
| [`ZeroAsymptotics`](Papers/arxiv_2212_02260/ZeroAsymptotics.lean) | Asymptotic expansions for ordered CRR zeros as $\lambda \to \infty$ and $\eta \to \pm\infty$ |

## Paper-to-Lean Correspondence

| Compiled TeX (`arXiv:2212.02260v3`) | Lean Declarations | Module |
| :--- | :--- | :--- |
| Sec. 1, unnumbered displays: $\widehat{\mathcal{P}}_n$, $\mathcal{P}_n$, ${}_2F_1$ representation | `monicCrrPoly`, `crrPoly`, `monicCrrPoly_eval_eq_ordinaryHypergeometric` | `Defs` |
| Sec. 2, Eqs. (2.1)–(2.2): $R_{II}$ recurrence, $c_n^{(b)}$, $d_{n+1}^{(\lambda)}$ | `crrCoeffC`, `crrCoeffD`, `crrPoly_succ_succ` | `Defs` |
| Sec. 2: real simple zeros and interlacing | `crrZero`, `strictMono_crrZero`, `crrZero_interlace` | `ZerosAndSturm` |
| Sec. 2, Eq. (2.3): generalized eigenvalue problem $\mathbf{A}_n^{(b)} u = x \mathbf{B}_n^{(b)} u$ | `crrMatrixA`, `crrMatrixB`, `det_smul_crrMatrixB_sub_crrMatrixA`, `exists_ne_zero_mulVec_eq_of_eval_crrPoly_eq_zero`, `exists_ne_zero_mulVec_eq_iff` | `Defs` |
| Sec. 2, Eq. (2.4): second-order differential equation | `crrPoly_ode_poly`, `crrPoly_ode` | `Defs` |
| Sec. 2, Theorem 2.1 (Sturm Comparison Theorem) | `sturmComparison_counterexample`, `sturmComparison_counterexample_Ioo`, `sturmComparison_repaired`, `sturmComparison_repaired_of_not_eqOn` | `SturmConvexity` |
| Sec. 2, Theorem 2.2 (Convexity Theorem) | `convexityTheorem_antitone`, `convexityTheorem_strictAnti`, `convexityTheorem_monotone`, `convexityTheorem_strictMono` | `SturmConvexity` |
| Sec. 2, Lemma 2.1 (Dimitrov–Nikolov inequality) | `dimitrovNikolov_ineq`, `dimitrovNikolov_strict_ineq`, `crrPoly_dimitrovNikolov_strict_ineq` | `SturmConvexity` |
| Sec. 3, Theorem 3.1 (extreme zero bounds) & Eq. (3.1) | `crrDiscriminant`, `crrLowerBound`, `crrUpperBound`, `crrZero_bounds` | `BoundsAndConvexity` |
| Sec. 3, Eqs. (3.2)–(3.3): Sturm–Liouville transform | `crrThetaZero`, `crrSturmPotential`, `crrSturmSol`, `isSturmLiouvilleSolOn_crrSturmSol` | `ZerosAndSturm` |
| Sec. 3, Theorem 3.2 (convexity of CRR zeros), Cases I–III, IV (printed `VI`), V, $\lambda = 1$ | `crrCritRatio`, `crrZero_concave_neg_*`, `crrZero_convex_*`, `crrPoly_shift_*`, `crrThetaZero_*` | `BoundsAndConvexity` |
| Sec. 3, Corollary 1 (following Theorem 3.2; consecutive zero spacing) | `crrMinPotentialF`, `crrMinPotentialG`, `crrThetaZero_dist_lt_of_lt_one`, `sqrt_crrMinPotentialF_mul_crrThetaZero_dist_le`, `crrThetaZero_dist_gt_of_one_lt`, `crrThetaZero_dist_caseIII_eta_zero_counterexample`, `crrThetaZero_dist_gt_of_lam_eq_one`, `crrThetaZero_dist_ge_of_lam_eq_one` | `BoundsAndConvexity` |
| Sec. 3, Theorem 3.3 (density of CRR zeros) | `crrZeroSet`, `exists_many_zeros_crrPoly_in_Ioo`, `dense_crrZeroSet` | `Density` |
| Sec. 3, Eq. (3.5) ($k$-th associated CRR recurrence) | `assocCrrPoly`, `assocCrrZero`, `assocCrrZero_interlace` | `Defs`, `ZerosAndSturm` |
| Sec. 3, Corollary 2 (following Theorem 3.3; density of $k$-th associated CRR zeros) | `assocCrrZeroSet`, `assocCrrPoly_wronskian`, `assocCrrZero_shift_interlace`, `dense_assocCrrZeroSet` | `Density` |
| Sec. 3, Eqs. (3.6)–(3.7): chain parameters | `crrMinParam`, `crrMaxParam`, `crrMinParam_le_of_chain`, `le_crrMaxParam_of_chain` | `OpucRealization` |
| Sec. 3, Theorem 3.4 & Eq. (3.8) (orthogonality and associated-polynomial integral identity) | `crrTau`, `crrVerblunskyBeta`, `crrGamma`, `crrOpucMeasure`, `crrLineMeasure`, `crr_rational_orthogonality`, `crr_rational_orthogonality_of_verblunsky`, `crrAssocIntegral_eq_assocCrrPoly_pred`, `crrAssocIntegral_eq_assocCrrPoly_pred_of_verblunsky` | `Orthogonality`, `MeasureIdentification` |
| Sec. 3, unnumbered display: explicit $k = 0$ weight | `crrWeight`, `integral_crrWeight_eq_one`, `crrMeasureZero`, `integral_pow_mul_crrPoly_div_crrMeasureZero`, `crrLineMeasure_zero_eq_crrMeasureZero` | `ExplicitWeight`, `MeasureIdentification` |
| Sec. 4, Eq. (4.1) & Theorem 4.1 (Hermite and Laguerre polynomial asymptotics) | `crrHermitePoly`, `crrLaguerrePoly`, `crrHermitePoly_expansion`, `crrHermiteRescaled_isBigO`, `crrLaguerrePoly_expansion`, `crrLaguerreRescaled_isBigO` | `Asymptotics` |
| Sec. 4, Theorem 4.2 (asymptotics of CRR zeros) | `crrZero_asymptotic_lambda_uniform_bound`, `crrZero_asymptotic_lambda`, `crrZero_asymptotic_lambda_rpow`, `crrZero_asymptotic_eta_uniform_bound`, `crrZero_asymptotic_eta`, `crrZero_asymptotic_eta_atBot` | `ZeroAsymptotics` |

## Formalization Notes

All references below are to `arXiv:2212.02260v3` (2022-12-05). Each of the four statement discrepancies below is resolved in Lean with both a compiling counterexample to the literal printed phrasing and a sharp repaired theorem proving all downstream results (no compiled claim is omitted).

1. **Local vs. global potential separation in Theorem 2.1 (Sturm Comparison Theorem, Section 2, `arXiv:2212.02260v3`)**:
   - *Printed statement*: Assumes $f, F \in C(r, s)$ with $f(x) \le F(x)$ and $f \not\equiv F$ globally on $(r, s)$, and concludes that between consecutive zeros $r < x_1 < x_2 < s$ of a nontrivial solution $y'' + fy = 0$, any nontrivial solution $Y'' + FY = 0$ has at least one sign variation in $(x_1, x_2)$.
   - *Formalization note*: Requiring $f \not\equiv F$ only globally on $(r, s)$ allows $f$ and $F$ to agree on $[x_1, x_2]$ and differ outside $[x_1, x_2]$, in which case $Y$ can agree with $y$ on $(r, x_2]$ and have no zero or sign variation in $(x_1, x_2)$.
   - *Counterexample & repair*: `Papers.arxiv_2212_02260.sturmComparison_counterexample` and `Papers.arxiv_2212_02260.sturmComparison_counterexample_Ioo` in [`SturmConvexity.lean`](Papers/arxiv_2212_02260/SturmConvexity.lean) construct $(r, s) = (-1, 7)$, $x_1 = 0$, $x_2 = \pi$, $f \equiv 1$, $y(x) = \sin x$, and smooth `sturmCounterexampleF`, `sturmCounterexampleY` agreeing with $1, \sin x$ on $(-1, 2\pi]$ and perturbed on $(2\pi, 7)$ so $Y > 0$ on $(0, \pi)$. The sharp repaired theorems `Papers.arxiv_2212_02260.sturmComparison_repaired` and `Papers.arxiv_2212_02260.sturmComparison_repaired_of_not_eqOn` localize non-identity to $\exists x_0 \in (x_1, x_2), f(x_0) < F(x_0)$ (equivalently $\neg\,\mathrm{Set.EqOn}\ f\ F\ (x_1, x_2)$), from which all downstream results (Theorem 2.2, Theorem 3.2, Corollary 1, Theorem 3.3, Corollary 2) are proved.

2. **Strict inequality at $\eta = 0$ in Corollary 1, Case III (Section 3, `arXiv:2212.02260v3`)**:
   - *Printed statement*: For $\lambda = 1$, $\eta \in \mathbb{R}$, and $n \ge 4$, states strict inequality $\theta_{n, k+1}^{(\eta,1)} - \theta_{n, k}^{(\eta,1)} > (\pi^2 / g_n^{(\eta)})^{1/2}$.
   - *Formalization note*: When $\lambda = 1$ and $\eta = 0$, the Sturm–Liouville potential $\Lambda_n(\theta) = (n + 1)^2 = g_n^{(0)}$ is constant, so consecutive angular zeros have exact spacing $\pi / (n + 1) = (\pi^2 / g_n^{(0)})^{1/2}$.
   - *Counterexample & repair*: `Papers.arxiv_2212_02260.crrThetaZero_dist_caseIII_eta_zero_counterexample` (via `Papers.arxiv_2212_02260.crrThetaZero_dist_lam_one_eta_zero`) in [`BoundsAndConvexity.lean`](Papers/arxiv_2212_02260/BoundsAndConvexity.lean) proves equality at $\lambda = 1, \eta = 0, n = 4$. The repaired theorems prove strict inequality `Papers.arxiv_2212_02260.crrThetaZero_dist_gt_of_lam_eq_one` for $\eta \ne 0$ and non-strict inequality `Papers.arxiv_2212_02260.crrThetaZero_dist_ge_of_lam_eq_one` for all $\eta \in \mathbb{R}$. (For Case I, `Papers.arxiv_2212_02260.sqrt_crrMinPotentialF_mul_crrThetaZero_dist_le` establishes the boundary-inclusive cross-multiplied bound $\sqrt{f_n^{(\eta,\lambda)}}(\theta_{n,k+1} - \theta_{n,k}) \le \pi$ for all $\eta^2 \le \lambda(1-\lambda)$ without dividing by $f_n = 0$, alongside strict inequality `Papers.arxiv_2212_02260.crrThetaZero_dist_lt_of_lt_one` for $\eta^2 < \lambda(1-\lambda)$.)

3. **Missing factor of `2` in Verblunsky coefficients in Theorem 3.4 (Section 3, `arXiv:2212.02260v3`)**:
   - *Printed statement*: Prints $\beta_{n-1}^{(b;k)} = \frac{1}{\tau_{n-1}^{(b;k)}} \frac{1 - M_n^{(\lambda;k)} - i c_{k+n}^{(b)}}{1 - i c_{k+n}^{(b)}}$ ($n \ge 1$).
   - *Formalization note*: Realizing the $R_{II}$ chain-sequence orthogonality relation requires $2 M_n^{(\lambda;k)}$ in place of $M_n^{(\lambda;k)}$ (matching Theorem 1.2 of Ismail and Sri Ranga, 2019). At $(k, \lambda, \eta) = (0, 1, 0)$, $M_1^{(1;0)} = 1/2$ and the Cayley pushforward of $d\varphi^{(1;0)}(x) = \frac{1}{\pi(1+x^2)}\,dx$ is normalized Lebesgue measure on `Circle` with $\beta_0 = 0$, whereas the printed formula gives $1/2$.
   - *Counterexamples & repair*: `Papers.arxiv_2212_02260.erratum1_verblunskyBeta_counterexample` ([`Orthogonality.lean`](Papers/arxiv_2212_02260/Orthogonality.lean)) and `Papers.arxiv_2212_02260.exists_opucMeasure_printedBeta_zero_one_zero` / `Papers.arxiv_2212_02260.erratum1_printedVerblunskyBeta_orthogonality_failure` ([`MeasureIdentification.lean`](Papers/arxiv_2212_02260/MeasureIdentification.lean)) refute the printed $n = 1$ coefficient and show every infinite-support probability measure on `Circle` without atom at $1$ realizing it yields rational moment $3/4 \ne 1/2 = \gamma_1^{(1;0)}$. The repaired `crrVerblunskyBeta` proves `Papers.arxiv_2212_02260.crr_rational_orthogonality` and `Papers.arxiv_2212_02260.crr_rational_orthogonality_of_verblunsky`.

4. **Index shift on the left-hand side of Eq. (3.8) (Theorem 3.4, Section 3, `arXiv:2212.02260v3`)**:
   - *Printed statement*: Prints $\mathcal{P}_n^{(k+1)}(b; x)$ on the left-hand side of the divided-difference integral over $t \in \mathbb{R}$.
   - *Formalization note*: Since $(1+x^2)^n \mathcal{P}_n^{(k)}(b;t) - (1+t^2)^n \mathcal{P}_n^{(k)}(b;x)$ is divisible by $t - x$ with quotient polynomial of degree $\le n - 1$ for $n \ge 1$ and $0$ for $n = 0$, the integral evaluates to $\mathcal{P}_{n-1}^{(k+1)}(b; x)$ for $n \ge 1$ and $0$ for $n = 0$.
   - *Counterexamples & repair*: `Papers.arxiv_2212_02260.erratum2_associated_eq_counterexample_zero` ($n = 0$: integral is $0 \ne 1$) and `Papers.arxiv_2212_02260.erratum2_associated_eq_counterexample_one` ($n = 1, k = 0, \lambda = 1, \eta = 0, x = 2$: integral is $1 \ne 2$) in [`Orthogonality.lean`](Papers/arxiv_2212_02260/Orthogonality.lean) refute the printed index $n$, while `Papers.arxiv_2212_02260.crrAssocIntegral_eq_assocCrrPoly_pred` and `Papers.arxiv_2212_02260.crrAssocIntegral_eq_assocCrrPoly_pred_of_verblunsky` prove the repaired Eq. (3.8) for all $n \ge 0$.

## Verification

Build the formalization and verify its axioms directly via:

```bash
lake build
lake exe runLinter --no-build
```
