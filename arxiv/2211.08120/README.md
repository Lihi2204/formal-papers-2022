# Formalization of `arXiv:2211.08120v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On the trace ratio method and Fisher's discriminant analysis for robust multigroup classification*
- **Author(s)**: Giulia Ferrandi, Igor V. Kravchenko, Michiel E. Hochstenbach, M. Rosário Oliveira
- **Copyright**: Copyright © 2022 Giulia Ferrandi, Igor V. Kravchenko, Michiel E. Hochstenbach, M. Rosário Oliveira (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.08120 (`arXiv:2211.08120v2`, source file `RobTRatios_v2.tex`, submitted 2022-11-15); arXiv math.ST (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, algebraic and probabilistic identities, propositions, theorems, corollaries, and exact theoretical scenario calculations in `arXiv:2211.08120v2` (`RobTRatios_v2.tex`, submitted 2022-11-15), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Open conjecture**: Conjecture 8 (`conj:1`, monotonicity of the optimal trace-ratio numerator, with explicit subspace uniqueness) is defined canonically as `Matrix.TraceRatioNumeratorMonotoneConjecture` in `PaperLib.Analysis.Matrix.TraceRatio`, and Corollary 9 (`trace_within_mono_of_conjecture`) is proved conditionally on that hypothesis.
- **Empirical plots and benchmark tables**: Sections 5.2–5.3 and 6 also present Monte Carlo simulation plots, Wilcoxon/Friedman statistical tables, and 10-fold cross-validation runs in R, while Section 7 summarizes conclusions in prose. Every mathematical result in those sections—theoretical Bayes optimality of QDA and LDA (Section 5.2), exact theoretical parameter and coefficient matrices (both FDA and TR) for Scenarios I–IV (Table 1 and Equations `eq:V_scenario O`–`eq:V_scenario IV` in Section 5.1), range projection onto the positive eigenspace of `W`, and the `k = p` distance-preservation and affine-equivariance contrast (Section 6)—is formalized.
- **Source discrepancies**: Six mathematical discrepancies in `arXiv:2211.08120v2` (`RobTRatios_v2.tex`) are documented with compiling counterexamples and repaired statements in [Formalization Notes](#formalization-notes).

## Shared Mathematical Foundations

General matrix trace-ratio optimization and perturbation theory developed independently of the paper reside in `PaperLib`:

- `PaperLib.Analysis.Matrix.TraceRatio`: trace ratio objective, Dinkelbach characterization, existence under the within-scatter rank threshold, spectral-gap uniqueness, subspace uniqueness (`Matrix.HasUniqueTraceRatioSubspace`), numerator-monotonicity conjecture (`Matrix.TraceRatioNumeratorMonotoneConjecture`), and global convergence of the Dinkelbach iteration.
- `PaperLib.Analysis.Matrix.TraceRatioPerturbation`: horizontal block spectral-norm inequalities, positive-definiteness preservation, quantitative and asymptotic Zhang–Yang perturbation bounds for optimal values and subspaces.

The paper modules also build directly on canonical shared carriers from `Mathlib`, `TauCeti`, and `PaperLib`, including `ProbabilityTheory.multivariateGaussian`, `TauCeti.Probability.multivariateGaussianPDFReal`, `TauCeti.Probability.finiteMixtureMeasure`, `TauCeti.covMatrix`, `ProbabilityTheory.mahalanobisSq`, `Matrix.IsPencilEigenpair`, `Matrix.stiefelMatrixSet`, `Matrix.orthonormalProjMat`, and `Matrix.log_det_le_trace_sub_card`.

## Section-to-Module Mapping

All paper declarations live inside `namespace Papers.arxiv_2211_08120` and are re-exported by `Papers/arxiv-2211.08120.lean`.

| Paper Section | Source Items (`RobTRatios_v2.tex`) | Lean Module |
| :--- | :--- | :--- |
| Sections 1 & 2 | Population mean & covariance decomposition (`eq:E(X)`, `eq:Var(X)`), subspace angle, sample scatter matrices & rank bounds (`eq:SbSw`) | `Papers/arxiv-2211.08120/ScatterMatrices.lean` |
| Section 2.1 | Fisher's Rayleigh quotient (`eq:FDA.MaxProblem`), Proposition 1 (`prop:gep`, `eq:gep1`), constrained & generalized Rayleigh trace formulations (`eq:gep`) | `Papers/arxiv-2211.08120/FisherDiscriminant.lean` |
| Sections 2.2 & 5.2 | QDA & LDA discriminant scores (`eq:lda`), projected Euclidean score (`eq:fda-classifier`), Gaussian log-density correspondence, Bayes optimality | `Papers/arxiv-2211.08120/BayesDiscriminant.lean` |
| Section 2.2 | Proposition 2 (`prop:eulda`), Proposition 3 (`prop:eulowrank`) reduced-rank Mahalanobis decomposition, constrained Gaussian MLE & `S_pooled` counterexamples | `Papers/arxiv-2211.08120/ReducedRankLDA.lean` |
| Section 2.3 | Projected scatter trace identities, `k = 1` FDA–TR equivalence, Proposition 4 (`prop:rank`), convex-combination constraints, Algorithm 1 convergence & uniqueness, TR classifier invariance | `Papers/arxiv-2211.08120/TraceRatioOptimization.lean` |
| Section 2.4 | FDA subspace nesting, Proposition 5 (FDA traces & trace ratio), exact `3 × 3` TR non-nesting witness, Proposition 7 (`Decrease_of_rho`), Conjecture 8 (`conj:1`), Corollary 9 conditional on `Matrix.TraceRatioNumeratorMonotoneConjecture` & non-unique decrease counterexample | `Papers/arxiv-2211.08120/TraceRatioDimension.lean` |
| Section 3.1 | Single-group Bernoulli contamination mean & covariance (`eq:Bc_4`, `eq:varz1`), multi-group contaminated scatter matrices (`eq:Bc_5`, `eq:W_contam`, `eq:B_contam`) | `Papers/arxiv-2211.08120/ContaminationModel.lean` |
| Section 3.1 | Mixture-measure realization bridge, single-class exact & `o(ε)` expansions (`eq:cont-oneclass`), `Σ` vs. `Σ₁` counterexample | `Papers/arxiv-2211.08120/SingleClassContamination.lean` |
| Section 3.2 | Theorem 10 (`thm:pert`), indefinite-`B` counterexample, single-class spectral norm bounds, repaired `eq:Upperlim_TR` & extra-`p₁` counterexamples | `Papers/arxiv-2211.08120/ContaminationPerturbation.lean` |
| Sections 4, 5.1 & 6 | Robust scatter matrices (`eq:sbsw-rob`) & projected rLDA, Scenarios I–IV theoretical FDA & TR matrices (`tab:scheme`, `eq:V_scenario O`–`IV`) & Scenario III counterexamples, range projection & `k = p` contrast | `Papers/arxiv-2211.08120/RobustAndScenarios.lean` |

## Formalization Notes

All items below refer to the compiled LaTeX source `RobTRatios_v2.tex` of `arXiv:2211.08120v2` (submitted 2022-11-15). Each discrepancy is accompanied by a compiling counterexample on genuine mathematical objects satisfying the paper's standing hypotheses, together with the corresponding repaired statement.

### 1. Constrained Gaussian MLE covariance scaling in Proposition 3 (`prop:eulowrank`)

- **Location**: `arXiv:2211.08120v2`, `RobTRatios_v2.tex`, Section 2.2, Proposition 3 (`prop:eulowrank`, line 429).
- **Discrepancy**: The proposition states that the constrained Gaussian maximum likelihood covariance estimator (when the group means are restricted to a $k$-dimensional affine subspace) is
  $$\widehat{\mathbf{\Sigma}} = \mathbf{S}_{\mathrm{pooled}} + (\mathbf{I}_p - \mathbf{S}_{\mathrm{pooled}}\mathbf{V}_{\mathrm{FDA}}\mathbf{V}_{\mathrm{FDA}}^T)\,\mathbf{B}\,(\mathbf{I}_p - \mathbf{S}_{\mathrm{pooled}}\mathbf{V}_{\mathrm{FDA}}\mathbf{V}_{\mathrm{FDA}}^T)^T,$$
  where $\mathbf{S}_{\mathrm{pooled}} = \frac{n}{n-g}\mathbf{W}$ is the unbiased pooled covariance estimator rather than the maximum-likelihood within-class scatter matrix $\mathbf{W}$. While the algebraic Mahalanobis decomposition in line 436 holds for both $\mathbf{S}_{\mathrm{pooled}}$ and $\mathbf{W}$ (using the corresponding $\mathbf{S}_{\mathrm{pooled}}$- or $\mathbf{W}$-orthonormal scaling of $\mathbf{V}_{\mathrm{FDA}}$), the Gaussian log-likelihood is maximized strictly at the $\mathbf{W}$-based estimator and not at the $\mathbf{S}_{\mathrm{pooled}}$-based estimator whenever $g > 0$ and $n > g$.
- **Repaired statements and counterexamples**: `Papers/arxiv-2211.08120/ReducedRankLDA.lean`:
  - `mahalanobisSq_reducedRankCovEst_eq` (Mahalanobis decomposition for any SPD within-class matrix `S`, covering both `S_pooled` and `W`).
  - `gaussianSampleLogLik_le_reducedRank_mle` (global constrained Gaussian MLE optimality at `W`).
  - `gaussianSampleLogLik_samplePooledCov_lt_mle` (strict suboptimality of the `S_pooled` formula for every sample with `g > 0`, `n_j ≥ 2`, and SPD `W`).
  - `errata_prop_eulowrank_spooled_not_mle` and `errata_prop_eulowrank_spooled_not_mle_strict_rank` (explicit concrete samples demonstrating strict suboptimality for both full rank and strict reduced rank `k < r`).

### 2. Subscript omission in single-class within-class expansion (`eq:cont-oneclass`)

- **Location**: `arXiv:2211.08120v2`, `RobTRatios_v2.tex`, Section 3.1, Equation `eq:cont-oneclass` (line 751).
- **Discrepancy**: The first-order expansion for the single-class contaminated within-class covariance matrix writes
  $$\mathbf{W}_Z = \mathbf{W} + \varepsilon p_1 [({}^c\mathbf{\Sigma}_1 - \mathbf{\Sigma}) + \Delta_1 \Delta_1^T] + o(\varepsilon),$$
  omitting the subscript $1$ on $\mathbf{\Sigma}_1$. Because $\mathbf{\Sigma} = \mathbf{W} + \mathbf{B}$ denotes the total population covariance matrix in Section 1 (`eq:Var(X)`), replacing $\mathbf{\Sigma}_1$ by $\mathbf{\Sigma}$ introduces an $O(\varepsilon)$ error term $-\varepsilon p_1 (\mathbf{\Sigma} - \mathbf{\Sigma}_1)$ whenever $\mathbf{\Sigma} \ne \mathbf{\Sigma}_1$, in contrast with the exact multi-group formula in `eq:W_contam` (line 699).
- **Repaired statements and counterexample**: `Papers/arxiv-2211.08120/SingleClassContamination.lean`:
  - `contamWithinCov_singleClass` and `contamWithinCov_singleClass_isLittleO` (exact and $o(\varepsilon)$ expansions with ${}^c\mathbf{\Sigma}_{j_0} - \mathbf{\Sigma}_{j_0}$).
  - `errata_contOneClass_sigma_vs_sigma1_counterexample` (explicit two-group, two-dimensional homoscedastic mixture with $\mathbf{W} = \mathbf{I}_2$, $\mathbf{\Sigma} = \mathrm{diag}(2, 1) \ne \mathbf{\Sigma}_1$, showing that the subscriptless expression fails to match $\mathbf{W}_Z$ up to $o(\varepsilon)$).

### 3. Missing absolute value on $\rho(\mathbf{V}_{\mathrm{TR}})$ in Theorem 10 (`thm:pert`)

- **Location**: `arXiv:2211.08120v2`, `RobTRatios_v2.tex`, Section 3.2, Theorem 10 (`thm:pert`, lines 772–777).
- **Discrepancy**: Theorem 10 assumes only that $\mathbf{B}$ is symmetric and $\mathbf{W}$ is SPD, yet defines $\sigma = \|\Delta\mathbf{B}\| + \rho(\mathbf{V}_{\mathrm{TR}})\|\Delta\mathbf{W}\| \le (1 + \rho(\mathbf{V}_{\mathrm{TR}}))\eta$ without absolute values around $\rho(\mathbf{V}_{\mathrm{TR}})$. If $\mathbf{B}$ is indefinite or negative definite so that $\rho(\mathbf{V}_{\mathrm{TR}}) < 0$, then for $\Delta\mathbf{B} = \mathbf{0}$ and $\Delta\mathbf{W} = \eta\mathbf{I}$ the expression $\sigma$ is strictly negative, causing the right-hand side of line 775 to become strictly negative for sufficiently small $\eta > 0$ and therefore smaller than the nonnegative left-hand side.
- **Repaired statements and counterexample**: `Papers/arxiv-2211.08120/ContaminationPerturbation.lean` (built on `PaperLib/Analysis/Matrix/TraceRatioPerturbation.lean`):
  - `thm_pert_symm` (repaired general statement using $|\rho(\mathbf{V}_{\mathrm{TR}})|$ for arbitrary symmetric $\mathbf{B}$).
  - `thm_pert_posSemidef` (exact paper formula without absolute values under the additional hypothesis $\mathbf{B} \succeq 0$, which ensures $\rho(\mathbf{V}_{\mathrm{TR}}) \ge 0$).
  - `errata_thm_pert_indefinite_B_counterexample` (explicit $2 \times 2$ counterexample with $\mathbf{B} = \mathrm{diag}(-2, -4)$, $\mathbf{W} = \mathbf{I}_2$, $k = 1$, $\rho = -2$, $\gamma = 2 > 0$, showing that no $r = o(\eta)$ can make the un-abs'd bound hold for all small $\eta > 0$).

### 4. Spurious factor of $p_1$ in single-class $\|\Delta\mathbf{W}\|$ and `eq:Upperlim_TR`

- **Location**: `arXiv:2211.08120v2`, `RobTRatios_v2.tex`, Section 3.2, lines 793, 800, 806–808, and Equation `eq:Upperlim_TR` (line 814).
- **Discrepancy**: From `eq:cont-oneclass` under ${}^c\mathbf{\Sigma}_1 = \mathbf{\Sigma}_1$, the exact single-class within-class perturbation is $\Delta\mathbf{W} = \varepsilon(1 - \varepsilon) p_1 \Delta_1 \Delta_1^T$, whose spectral norm is $\|\Delta\mathbf{W}\| = \varepsilon(1 - \varepsilon) p_1 \|\Delta_1\|^2$. Line 793 instead writes $\|\Delta\mathbf{W}\| \le \varepsilon p_1^2 \|\Delta_1\|^2 + o(\varepsilon)$ with an extraneous factor of $p_1$, which propagates into the block norm bound (line 800) and into the final asymptotic subspace upper bound `eq:Upperlim_TR` (line 814), replacing $\rho(\mathbf{V}_{\mathrm{TR}})\|\Delta_1\|$ with $p_1 \rho(\mathbf{V}_{\mathrm{TR}})\|\Delta_1\|$.
- **Repaired statements and counterexamples**: `Papers/arxiv-2211.08120/ContaminationPerturbation.lean`:
  - `spectralNorm_contamWithinCov_sub_singleClass`, `spectralNorm_contamWithinCov_sub_singleClass_le`, `spectralNorm_fromCols_singleClass_isLittleO` (exact and repaired norm bounds without the extra $p_1$).
  - `singleClass_traceRatio_perturbation_tau_isLittleO` and `singleClass_traceRatio_perturbation_cond_isLittleO` (repaired asymptotic upper bounds matching lines 808 and 814 with $\rho(\mathbf{V}_{\mathrm{TR}})\|\Delta_1\|$).
  - `errata_singleClass_deltaW_norm_counterexample` (disproving line 793 for every $0 < p_1 < 1$ and $\Delta_1 \ne 0$).
  - `errata_upperlim_TR_counterexample` (explicit non-degenerate three-group, two-dimensional mixture with $p_1 = 1/32$, $\boldsymbol{\delta}_1 = \mathbf{0}$, and $\mathbf{W} = \mathbf{I}_2$, proving that no $r = o(\varepsilon)$ can make the printed `eq:Upperlim_TR` hold for all sufficiently small $\varepsilon > 0$).

### 5. Scenario III theoretical FDA and TR coefficient matrices (`tab:scheme` vs. `eq:V_scenario II`)

- **Location**: `arXiv:2211.08120v2`, `RobTRatios_v2.tex`, Section 5.1, Table 1 (`tab:scheme`, lines 945–959) and Equation `eq:V_scenario II` (lines 1071–1080).
- **Discrepancy**: With Table 1's convention that omitted entries represent zeros, the third row of $\mathbf{M}^{(\mathrm{III})}$ is $[1, 0, 1, 0]$, yielding overall mean $\boldsymbol{\mu}^{(\mathrm{III})} = [0, 0, 1/2]^T$ and between-class covariance $\mathbf{B}^{(\mathrm{III})} = \mathrm{diag}(50, 9/2, 1/4)$ alongside $\mathbf{W}^{(\mathrm{III})}$. For this pencil $(\mathbf{B}^{(\mathrm{III})}, \mathbf{W}^{(\mathrm{III})})$:
  1. The second generalized eigenvector (normalized with second entry $1$) is $[0, 1, -64 + \sqrt{4114}]^T \approx [0, 1, 0.14047]^T$, whereas Equation `eq:V_scenario II` reports $[0, 1, 0.125]^T$.
  2. The unique $k = 2$ trace-ratio optimal subspace has optimal value $\rho^* = \frac{8312 + 2\sqrt{490042}}{383} \approx 25.35786$ and second orthonormal column $[0, u_2, u_3]^T$ with $u_2 \approx 0.14537 \in (0.145, 0.146)$ and $u_3 \approx 0.98938 \in (0.989, 0.990)$, whereas Equation `eq:V_scenario II` reports $0.147$ and $0.989$.
  By contrast, if the third row of $\mathbf{M}^{(\mathrm{III})}$ is constant (giving $\mathbf{B}_{\mathrm{alt}}^{(\mathrm{III})} = \mathrm{diag}(50, 9/2, 0)$), the second generalized eigenvector is exactly $[0, 1, 1/8]^T = [0, 1, 0.125]^T$ and the unique $k = 2$ trace-ratio maximizer has $\rho^*_{\mathrm{alt}} = \frac{8288 + 8\sqrt{29621}}{383} \approx 25.23462$ with $u_2 \approx 0.14714 \in (0.147, 0.148)$ and $u_3 \approx 0.98912 \in (0.989, 0.990)$, agreeing with Equation `eq:V_scenario II` to three decimal places.
- **Repaired statements and counterexamples**: `Papers/arxiv-2211.08120/RobustAndScenarios.lean`:
  - `scenarioIIIBetween_eq`, `scenarioIIIWithin_eq`, and `scenarioIIIFDA_v2_eigenpair` (exact scatter matrices and second generalized eigenvector $[0, 1, -64 + \sqrt{4114}]^T$ for Table 1's $\mathbf{M}^{(\mathrm{III})}$).
  - `errata_scenarioIII_v2_not_genEigenvector` (proof that $[0, 1, 1/8]^T$ is not a generalized eigenvector of $(\mathbf{B}^{(\mathrm{III})}, \mathbf{W}^{(\mathrm{III})})$ for any eigenvalue $\lambda \in \mathbb{R}$).
  - `isTraceRatioMax_scenarioIII` and `errata_scenarioIII_tr_not_printed` (exact $k = 2$ trace-ratio maximizer, unique subspace, and proof that every maximizer satisfies $|U_{1, 1}| < 0.146$ and $U_{1, 1} \ne 0.147$).
  - `scenarioIII_constRow3_genEigenvector` and `isTraceRatioMax_scenarioIII_constRow3` (exact generalized eigenvector $[0, 1, 1/8]^T$ with $\lambda = 288/127$ and exact $k = 2$ trace-ratio maximizer with $u_2 \in (0.147, 0.148)$ and $u_3 \in (0.989, 0.990)$ when row 3 of $\mathbf{M}^{(\mathrm{III})}$ is constant).

### 6. Subspace-uniqueness hypothesis in Conjecture 8 (`conj:1`) and Corollary 9

- **Location**: `arXiv:2211.08120v2`, `RobTRatios_v2.tex`, Section 2.4, Conjecture 8 (`conj:1`, lines 585–588) and Corollary 9 (lines 592–601).
- **Discrepancy**: Conjecture 8 and Corollary 9 refer to $\mathbf{V}_{\mathrm{TR}}^{(k)}$ as "the quantity determined by the trace ratio method" without stating a uniqueness condition on the optimal $k$-dimensional trace-ratio subspace. When the trace-ratio maximizer subspace is not unique—for example, when $\mathbf{B} = \mathrm{diag}(20, 2, 2) = 2\mathbf{W}$ and $\mathbf{W} = \mathrm{diag}(10, 1, 1)$ so every Stiefel matrix attains $\rho = 2$—choosing $\mathbf{V}_1 = [1, 0, 0]^T$ for $k = 1$ and $\mathbf{V}_2 = [e_2, e_3]$ for $k = 2$ yields $\mathrm{tr}(\mathbf{V}_2^T \mathbf{B} \mathbf{V}_2) = 4 < 20 = \mathrm{tr}(\mathbf{V}_1^T \mathbf{B} \mathbf{V}_1)$ and $\mathrm{tr}(\mathbf{V}_2^T \mathbf{W} \mathbf{V}_2) = 2 < 10 = \mathrm{tr}(\mathbf{V}_1^T \mathbf{W} \mathbf{V}_1)$, so neither quantity is non-decreasing across arbitrary maximizers.
- **Repaired statements and counterexample**: `PaperLib/Analysis/Matrix/TraceRatio.lean` and `Papers/arxiv-2211.08120/TraceRatioDimension.lean`:
  - `Matrix.HasUniqueTraceRatioSubspace` and `Matrix.TraceRatioNumeratorMonotoneConjecture` (canonical open-conjecture predicate explicitly assuming unique trace-ratio subspaces at dimensions $k$ and $k + 1$).
  - `trace_within_ratio_ge_between_ratio` (unconditional ratio inequality of Corollary 9 for any nonzero $\mathbf{B} \succeq 0$ and $\mathbf{W} \succ 0$) and `trace_within_mono_of_conjecture` (Corollary 9 conditional on `Matrix.TraceRatioNumeratorMonotoneConjecture` under subspace uniqueness).
  - `exists_nonunique_traceRatioMax_numerator_decrease` (explicit $3 \times 3$ positive-definite counterexample when subspace uniqueness fails).
