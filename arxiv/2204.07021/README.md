# On Measuring Model Complexity in Heteroscedastic Linear Regression (`arXiv:2204.07021v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in **Bo Luan, Yoonkyung Lee, and Yunzhang Zhu**,
*On Measuring Model Complexity in Heteroscedastic Linear Regression* (`arXiv:2204.07021v1`).

## Formalization Notes

All notes below refer to the compiled preprint `arXiv:2204.07021v1`
(`predictive_df_wls_arxiv.tex`).

### 1. Missing $1/n$ Factor on the Training-Set Sum in Proposition 3.1(ii)

- **Location in `arXiv:2204.07021v1`**: Section 3.2, Proposition 3.1(ii)
  (`predictive_df_wls_arxiv.tex` lines 350–353).
- **Source statement**:
  $$\mathrm{df}_{\mathrm{R}} - \mathrm{df}_{\mathrm{F}} = \frac{n}{2\bar{w}}\sum_{i=1}^n \tau_i
    \left[\mathbb{E}\!\left(w_\ast
      \left(\frac{\partial \mathbb{E}(\hat{\mu}_\ast \mid \mathbf{x}_\ast, \mathbf{X})}
        {\partial \mu_i}\right)^2 \;\middle|\; \mathbf{X}\right) -
      \sum_{j=1}^n w_j
      \left(\frac{\partial \mathbb{E}(\hat{\mu}_j \mid \mathbf{X})}{\partial \mu_i}\right)^2\right].$$
- **Note**: In Equation (3.7) (line 333) and Proposition 3.1(i)
  (line 347), the training-set trace $\mathrm{tr}(\mathbf{W}\mathbf{H}\mathbf{T}\mathbf{H}^\top)$
  carries a factor $\frac{1}{n}$. In Appendix A.2 (line 772), the proof establishes the unnormalized
  identity
  $\sum_{i=1}^n \tau_i \sum_{j=1}^n w_j (\partial \mathbb{E}(\hat{\mu}_j \mid \mathbf{X}) /
  \partial \mu_i)^2 = \mathrm{tr}(\mathbf{W}\mathbf{H}\mathbf{T}\mathbf{H}^\top)$, which must be
  multiplied by $\frac{1}{n}$ upon substitution into Equation (3.7). Without $\frac{1}{n}$, for
  intercept-only OLS on $n = 2$ homoscedastic observations with $w_1 = w_2 = \tau_1 = \tau_2 = 1$,
  $X = (1, 1)^\top$, $H = \frac{1}{2}\mathbf{1}\mathbf{1}^\top$, and test point $x_\ast = 1$
  ($h_\ast = (1/2, 1/2)^\top$), the true difference $\mathrm{df}_{\mathrm{R}} -
  \mathrm{df}_{\mathrm{F}}$ equals $0$, whereas the displayed formula without $\frac{1}{n}$
  evaluates to $-1/2$.
- **Lean declarations**:
  - Counterexample: `Papers.arxiv_2204_07021.prop_dfR_gdf_missing_factor_counterexample`
    (`Papers/arxiv-2204.07021/BiasVariance.lean`).
  - Amended statement (restoring $\frac{1}{n}$ before $\sum_{j=1}^n w_j (\cdots)^2$):
    `Papers.arxiv_2204_07021.dfR_sub_dfF_gdf_representation`
    (`Papers/arxiv-2204.07021/BiasVariance.lean`).

### 2. Missing $\bar{w}^{-1} = \zeta_\tau$ Factor in the Matrix $\mathbf{R}$ of Equation (4.7)

- **Location in `arXiv:2204.07021v1`**: Section 4.2, Equation (4.7)
  (`predictive_df_wls_arxiv.tex` lines 450–453).
- **Source statement**: Setting evaluation weights $\mathbf{W} = \mathbf{T}^{-1}$ ($w_i = 1/\tau_i$)
  in Equation (4.2) (line 367), lines 450–453 write
  $$\mathrm{df}_{\mathrm{R}}(q) = \zeta_\tau p + \frac{n}{2} \mathrm{tr}\!\left[
    (\mathbf{X}^\top \mathbf{Q} \mathbf{X})^{-1} \mathbf{X}^\top \mathbf{Q} \mathbf{T}
    \mathbf{Q} \mathbf{X} (\mathbf{X}^\top \mathbf{Q} \mathbf{X})^{-1} \mathbf{R}\right],
    \qquad \mathbf{R} = \bm{\Sigma} - \mathbf{X}^\top \mathbf{T}^{-1} \mathbf{X} / n.$$
- **Note**: In Equation (4.2), the second factor inside the trace is
  $\bm{\Sigma} - \frac{1}{n\bar{w}} \mathbf{X}^\top \mathbf{W} \mathbf{X}$. When $w_i = 1/\tau_i$,
  $\bar{w} = \frac{1}{n}\sum_{i=1}^n \tau_i^{-1} = \zeta_\tau^{-1}$, which is strictly greater than
  $1$ whenever $\tau_1, \dots, \tau_n$ are non-constant with $\bar{\tau} = 1$ (by the strict
  harmonic–arithmetic mean inequality). Thus substituting $\mathbf{W} = \mathbf{T}^{-1}$ gives
  $\mathbf{R} = \bm{\Sigma} - \frac{1}{n\bar{w}} \mathbf{X}^\top \mathbf{T}^{-1} \mathbf{X} =
  \bm{\Sigma} - \frac{\zeta_\tau}{n} \mathbf{X}^\top \mathbf{T}^{-1} \mathbf{X}$. On a concrete
  heteroscedastic WLS instance with $n = 2$, $p = 1$, $X = (1, -1)^\top$, $\tau = (1/2, 3/2)$
  ($\mathbb{E}[\tau(X)] = \bar{\tau} = 1$, $\zeta_\tau = 3/4$, $\bar{w} = 4/3$), and optimal weights
  $q = w = 1/\tau$, Equation (4.2) (and Equation (4.4)) gives $\mathrm{df}_{\mathrm{R}} = 3/4$,
  whereas using $\mathbf{R}_{\mathrm{paper}} = \bm{\Sigma} - \mathbf{X}^\top \mathbf{T}^{-1}
  \mathbf{X} / n$ gives $5/8 \neq 3/4$. Note that Theorem 4.3 and its proof in Appendix A.6 hold for
  every symmetric matrix $\mathbf{R}$ independent of $\mathbf{q}$ (with arbitrary non-symmetric
  $\mathbf{R}$ symmetrized to $\frac{1}{2}(\mathbf{R} + \mathbf{R}^\top)$ in
  `hasFDerivAt_dfRMatObjective`), so the gradient formula itself requires no modification.
- **Lean declarations**:
  - Counterexample: `Papers.arxiv_2204_07021.eq_dfR_wls_optimal_missing_barw_counterexample`
    (`Papers/arxiv-2204.07021/WlsBasic.lean`).
  - Scale-consistent identity: `Papers.arxiv_2204_07021.dfRWls_optimal_eval`
    (`Papers/arxiv-2204.07021/WlsBasic.lean`), together with both the general symmetric-$\mathbf{R}$
    and specialized $\mathrm{df}_{\mathrm{R}}(q)$ gradient theorems
    `Papers.arxiv_2204_07021.hasFDerivAt_dfRMatObjective_diagonal_of_isSymm` and
    `Papers.arxiv_2204_07021.hasFDerivAt_dfRWls_optimal_eval`
    (`Papers/arxiv-2204.07021/WeightGradient.lean`).

## Source & Attribution

- **Title**: *On Measuring Model Complexity in Heteroscedastic Linear Regression*
- **Author(s)**: Bo Luan, Yoonkyung Lee, Yunzhang Zhu
- **Copyright**: Copyright © 2022 Bo Luan, Yoonkyung Lee, Yunzhang Zhu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.07021 (`arXiv:2204.07021v1`); arXiv math.ST (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, remarks, propositions, theorems, analytical examples, and Appendix A
proofs in Sections 2–5 of `arXiv:2204.07021v1` are formalized inside
`namespace Papers.arxiv_2204_07021` under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with no external megatheorem axioms and no unproved conjecture
hypotheses:

- **Sections 2–3 & Appendices A.1–A.2** (`Defs.lean`, `BiasVariance.lean`):
  weighted training error $\mathrm{wErrT}_{X, y}$, weighted in-sample and out-of-sample prediction
  errors $\mathrm{wErrF}_{X, y}$ and $\mathrm{wErrR}_{X, y}$, expected optimism $\mathrm{wOptF}_X$
  and $\mathrm{wOptR}_X$, extended classical and predictive model degrees of freedom
  $\mathrm{df}_{\mathrm{F}}$ and $\mathrm{df}_{\mathrm{R}}$, unbiasedness of
  $\widehat{\mathrm{wErrF}}$, Remarks 3.1–3.3 (harmonic–arithmetic mean inequality and equality
  characterization for $\zeta_\tau \le \bar{\tau}$, homoscedastic leverage bounds and attainment,
  duplicate-data sum-of-squares decomposition and collapsed WLS vs. full OLS equivalence),
  heteroscedastic and homoscedastic bias–variance decompositions, and Proposition 3.1
  (covariance-penalty and generalized degrees-of-freedom representations of
  $\mathrm{df}_{\mathrm{R}} - \mathrm{df}_{\mathrm{F}}$).
- **Section 4.1 & Appendices A.3–A.5** (`WlsBasic.lean`, `SubsetRegression.lean`,
  `NormalApprox.lean`):
  weighted least squares Gram matrix, closed-form estimator $\hat{\beta}$ and strict variational
  optimality, hat matrix $H$ and test hat vector $h_\ast$, general WLS formulas for
  $\mathrm{df}_{\mathrm{F}}$ and $\mathrm{df}_{\mathrm{R}}$, subset-regression increments
  $\Delta \mathrm{df}_{\mathrm{F}}(p)$ (Theorem 4.1) and $\Delta \mathrm{df}_{\mathrm{R}}(p)$
  (Theorem 4.2), Schur complement positivity $a_{p, p+1} > 0$, optimal-weight orthogonality
  $(I_n - \tilde{H}) U M = 0$ and strict subset monotonicity of $\mathrm{df}_{\mathrm{R}}(p)$,
  concrete negativity witness for $\Delta \mathrm{df}_{\mathrm{R}}(p)$ under misspecified weights,
  effective sample size $n_\tau \le n$, and the exact algebraic, independence, Wishart law, and
  inverse-Wishart trace expectation steps underlying Remark 4.1 (Equation (4.5)).
  (In Remark 4.1 / Appendix A.5, the heuristic large-$n$ distributional approximation
  $\sum_{i=1}^n \frac{w_i}{n\bar{w}} z_i z_i^\top \stackrel{\mathrm{d}}{\approx} V / n_\tau$ from
  Pivaro et al. (2017) is an informal moment-matching approximation rather than an exact identity;
  its closed-form formula and every exact step in Appendix A.5 are formalized in
  `NormalApprox.lean`.)
- **Section 4.2 & Appendix A.6** (`WlsBasic.lean`, `WeightGradient.lean`):
  invariance $\mathrm{df}_{\mathrm{F}}(q) = \zeta_\tau p$ under optimal evaluation weights
  $w = 1/\tau$, pointwise and expected training / in-sample risk optimality of $q = 1/\tau$,
  Fréchet derivatives and Euclidean gradient of $\mathrm{df}_{\mathrm{R}}(q)$ with respect to
  fitting weights (Theorem 4.3), vanishing gradient at $q = 1/\tau$ and zero directional derivative
  along $q(\alpha; x) = (\alpha + (1 - \alpha)\tau(x))^{-1}$ at $\alpha = 0$ (Equation (4.8)), and a concrete
  $n = 3, p = 2$ heteroscedastic non-vacuity witness.
- **Section 5 & Appendix A.7** (`PredictionError.lean`):
  exact Craven–Wahba leave-one-out cross-validation (LOOCV) Gram invertibility characterization and
  residual shortcut $v_i - (h_i^{-i})^\top v^{-i} = (v_i - (H v)_i)/(1 - h_{ii})$ for refitted
  leave-$i$-out WLS models, excess-bias proxy $\frac{1}{n} \mu^\top A \mu$, unbiasedness of
  $\hat{\delta}$, positive truncation $\hat{\delta}_+ = \max(\hat{\delta}, 0)$, adjusted LOOCV
  decomposition $\widehat{\mathrm{wErrR}} = \widehat{\mathrm{wErrR}}_{\mathrm{loocv}} +
  \frac{1}{n}\sigma_\varepsilon^2 \xi_X$, Theorem 5.1 interpreting
  $\frac{1}{n}\sigma_\varepsilon^2 \xi_X$ via full-model and leave-one-out prediction-error
  variances, LOOCV and synthetic-data Monte Carlo estimators of $\mathrm{df}_{\mathrm{R}}$, and
  the exact isotropic OLS out-of-sample risk $\mathrm{ErrR}_X = 1 + \mathrm{tr}((X^\top X)^{-1})$.
- **Empirical sections outside formal theorem scope**: Section 6 (*Numerical Studies*, CART and NBE
  simulation benchmarks and real-data experiments) and Appendix B (*Data Analysis* tables and plots
  for U.S. county cancer mortality and King County house sales) are purely empirical studies and are
  not formalized as theorems.

See `## Formalization Notes` for formalization notes on two minor normalization-factor omissions in
displayed equations of `arXiv:2204.07021v1`, each accompanied by a compiling counterexample and
amended statement.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2204.07021.lean` | Top-level umbrella re-exporting all modules for `arXiv:2204.07021v1` |
| `Papers/arxiv-2204.07021/Defs.lean` | Weighted norms, arithmetic/harmonic means, $\mathrm{df}_{\mathrm{F}}$ and $\mathrm{df}_{\mathrm{R}}$, Remarks 3.1–3.3 |
| `Papers/arxiv-2204.07021/BiasVariance.lean` | In-sample optimism, bias–variance decompositions (Appendix A.1), Proposition 3.1 (Appendix A.2) |
| `Papers/arxiv-2204.07021/WlsBasic.lean` | WLS Gram matrix, estimator optimality, hat operators, Equations (4.1)–(4.8), weight path $q(\alpha; x)$ |
| `Papers/arxiv-2204.07021/SubsetRegression.lean` | Predictor augmentation, normalized projections/residuals, Theorems 4.1 and 4.2 (Appendices A.3–A.4) |
| `Papers/arxiv-2204.07021/NormalApprox.lean` | Optimal-weight subset monotonicity, effective sample size $n_\tau$, Remark 4.1 and Appendix A.5 |
| `Papers/arxiv-2204.07021/WeightGradient.lean` | Optimality of $q = 1/\tau$, Fréchet derivative and gradient of $\mathrm{df}_{\mathrm{R}}(q)$ (Theorem 4.3, Appendix A.6) |
| `Papers/arxiv-2204.07021/PredictionError.lean` | WLS LOOCV shortcut, $\hat{\delta}$ and $\widehat{\mathrm{wErrR}}$, Theorem 5.1 (Appendix A.7), synthetic $\widehat{\mathrm{df}}_{\mathrm{R}}$ |
