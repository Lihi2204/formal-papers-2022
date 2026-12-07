# Accelerated SGD for Non-Strongly-Convex Least Squares

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of *Accelerated SGD for Non-Strongly-Convex Least Squares* by Aditya Varre and Nicolas Flammarion (`arXiv:2203.01744v1`).

## Source & Attribution

- **Title**: *Accelerated SGD for Non-Strongly-Convex Least Squares*
- **Author(s)**: Aditya Varre, Nicolas Flammarion
- **Copyright**: Copyright © 2022 Aditya Varre, Nicolas Flammarion (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.01744 (`arXiv:2203.01744v1`); arXiv cs.LG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All definitions, assumptions, algorithms, spectral and Kronecker operator bounds, stochastic bias-variance recursions, Volterra last-iterate bounds, stochastic first-order lower bounds, averaged-iterate and last-iterate convergence theorems, step-size corollaries, and concrete anisotropic joint non-vacuity witnesses on infinite i.i.d. product spaces (`Measure.infinitePi`) are proved inside `namespace Papers.arxiv_2203_01744` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Three literal statement discrepancies in `arXiv:2203.01744v1` are resolved with compiling counterexamples and repaired theorems documented in [Formalization Notes](#formalization-notes):
- Missing factor of $d$ in the RHS of Lemma 28 (`asgd.tex:1021-1028`, repaired to $2d$).
- Literal matrix equality instead of Loewner upper bound in Lemma 30 (`asgd.tex:1191-1197`, repaired to $\preccurlyeq$).
- Missing spectral step-size condition $(\alpha + 2\beta)\mathbf{H} \preccurlyeq I$ in mini-batch Lemma 15 (`asgd.tex:329-341`) and mini-batch Theorem 1 (`acceleration.tex:581-586`, `asgd.tex:347`).

In addition, the formalization incorporates two harmless mathematical refinements relative to the source presentation:
- The discrete Volterra kernel sum in Lemma 21 (`final_iterate_volterra_bias`; cf. Lemma 8 in Section 6) matches its proof (`asgd.tex:651`) with kernel index $t - 1 - k$ summed over $k \in \{0, \dots, t - 1\}$ rather than the typographical index expression in `asgd.tex:626` and `acceleration.tex:909`.
- Generalized cumulative Nesterov potentials (`nesterovPotential_H_sum_general`, `nesterovPotential_H_inverse_general` in [`BiasVarianceBounds.lean`](Papers/arxiv_2203_01744/BiasVarianceBounds.lean)) omit the unnecessary $\alpha \le \beta$ restriction so that mini-batch Theorem 1 applies across larger batch sizes $b \ge 1$.

Empirical illustrations in Section 7 (`acceleration.tex:1014-1057`) and Figure 1 in Appendix B.3 (`asgd.tex:487-494`) are numerical plots rather than formalizable mathematical theorems.

## Module Architecture

| Module | Source Coverage | Key Declarations |
| :--- | :--- | :--- |
| [`Setup.lean`](Papers/arxiv_2203_01744/Setup.lean) | Sec. 2–4, App. A.1–A.2 (`alg:nesterov`, `asmp:*`, `eq:estimator`, `eq:minibatch`) | `popRisk`, `covMatrix`, `HasFourthMoment`, `HasNoiseCovariance`, `HasStatConditionNumber`, `HasUniformKurtosis`, `minibatchGrad`, `acsgdX`, `acsgdAvg`, rescaled recursions, excess risk identities |
| [`LowerBound.lean`](Papers/arxiv_2203_01744/LowerBound.lean) | Sec. 5, App. B.3 (Def. 4, Lem. 5, 16, 17) | `IsStochasticFirstOrderSeq`, `isStochasticFirstOrderSeq_acsgdX`, `expected_lowerBound_uniformOneHot`, `lemma_lowerBound`, `noAcceleration_weightedBasis`, `noAcceleration_of_posSemidef_trace_one` |
| [`TechnicalLemmas.lean`](Papers/arxiv_2203_01744/TechnicalLemmas.lean) | App. E, App. C.5 (Prop. 2 `pro:eigen-decomposition-A`, Lem. 35–39) | `gammaMat`, `alephMat`, `seriesLimitAleph`, `frobInner2_invA2Mat_gammaMat_pow_le`, `tsum_gammaMat_pow_alephMat`, `tsum_gammaMat_pow_onesMat2`, `stepWeightMat_mul_tsum_gammaMat_pow_onesMat2`, `tsum_nuSeries`, `tsum_nuSeries_complex` |
| [`Operators.lean`](Papers/arxiv_2203_01744/Operators.lean) | App. A.3–A.4, App. C.5 (Def. 9, Lem. 10, Rem. 11, Lem. 27–28) | `opT`, `opTil`, `opM`, `opTAdj`, `opTilAdj`, `opMAdj`, `opTMinibatch`, `opMMinibatch`, `nesterovPotential_H`, `nesterovPotential_H_inverse`, `errata_nesterovPotential_H_inverse_counterexample` |
| [`OperatorInverses.lean`](Papers/arxiv_2203_01744/OperatorInverses.lean) | App. D, App. A.3–A.4 (Prop. 1, Lem. 12, 15, 29–34) | `invOneSubOpTil`, `invOneSubOpT`, `almost_eigen_operators`, `almost_eigen_operators_minibatch`, `invOneSubOpT_xiMat_le_xiInvBound`, `errata_lemma30_eq_counterexample`, `errata_lemma15_minibatch_counterexample` |
| [`ProcessEngine.lean`](Papers/arxiv_2203_01744/ProcessEngine.lean) | App. A.3–A.4, C.2, C.4 (covariance/martingale/Duhamel infrastructure) | `genBias`, `genVar`, `genProd`, `stepJ`, `bias_engine`, `var_engine`, `duhamel_iterate_eq`, `loewnerLE_sum_iterate_of_bound`, `single_randJ_moments`, `expectMat_kron2_alephMat_noise_le` |
| [`StochasticProcess.lean`](Papers/arxiv_2203_01744/StochasticProcess.lean) | App. A.3, C.2, C.4 (Lem. 13, 14, 18, Def. 23, Lem. 24) | `bias_cov_recursion`, `bias_cov_duhamel`, `bias_variance_decomposition_avg`, `bias_variance_decomposition_last`, `var_sum_cov_eq`, `var_cov_le_sum_opT_iterate_xiMat` |
| [`MinibatchProcess.lean`](Papers/arxiv_2203_01744/MinibatchProcess.lean) | Sec. 3, App. A.4 (`eq:minibatch`) | `acsgdMinibatchX`, `acsgdMinibatchAvg`, `minibatch_bias_cov_duhamel`, `minibatch_var_sum_cov_eq`, `minibatch_bias_variance_decomposition_avg`, `integral_popRisk_sub_acsgdMinibatchAvg_eq`, `minibatch_var_cov_le_sum_opTMinibatch_iterate_xiMat` |
| [`BiasVarianceBounds.lean`](Papers/arxiv_2203_01744/BiasVarianceBounds.lean) | Sec. 6, App. C.2–C.5 (Lem. 6–8, 19–22, 25–26) | `nesterovPotential_H_sum_general`, `nesterovPotential_H_inverse_general`, `bias_cov_sum_sub_invOneSubOpTil_opM_le`, `frobInner_upsilonMat_biasSumTheta_le`, `final_iterate_volterra_bias`, `frobInner_upsilonMat_biasTheta_le`, `var_cov_le_xiInvBound`, `frobInner_upsilonMat_varSumTheta_le`, and mini-batch counterparts |
| [`MainTheorems.lean`](Papers/arxiv_2203_01744/MainTheorems.lean) | Sec. 3–4, App. A.4, App. B.1–B.2 (`thm:main` Thm. 1, `cor:main` Cor. 2, `thm:last-iterate` Thm. 3) | `theorem_main`, `corollary_main`, `theorem_minibatch_main`, `corollary_minibatch_main`, `theorem_lastIterate`, `corollary_lastIterate`, `corollary_lastIterate_noiseless`, `joint_nonvacuity_single_and_minibatch`, `joint_nonvacuity_bounds` |

## Formalization Notes

This document records compiled statement discrepancies identified during the Lean 4 formalization of Aditya Varre and Nicolas Flammarion, *Accelerated SGD for Non-Strongly-Convex Least Squares* (`arXiv:2203.01744v1`), along with compiling counterexamples and proved repaired statements under standard Lean axioms.

### 1. Missing Dimension Factor in Lemma 28 (`asgd.tex:1021-1028`)

- **Source statement**: Lemma 28 in Appendix C.5 (`asgd.tex:1021-1028`) states
  $$\left\langle \begin{bmatrix} 0 & 0 \\ 0 & \alpha^{-2}\mathbf{H}^{-1} \end{bmatrix}, \widetilde{\mathcal{T}}^{(t)} \circ \Xi \right\rangle \le 2$$
  under the step-size condition of Theorem 1.
- **Discrepancy**: In the proof (`asgd.tex:1075-1077`), each of the $d$ eigenmodes of $\mathbf{H}$ is bounded by $2$, and summing over $i = 1, \dots, d$ yields $2d$ rather than $2$. Whenever $d > 2$ and $t = 0$, the exact value is $d > 2$.
- **Compiling counterexample**: `Papers.arxiv_2203_01744.errata_nesterovPotential_H_inverse_counterexample` in [`Operators.lean`](Papers/arxiv_2203_01744/Operators.lean), instantiated on the uniform one-hot basis distribution over $\mathbb{R}^3$ ($d = 3$, $\mathbf{H} = \frac{1}{3} I_3$, $R = 1$, $\tilde{\kappa} = 3$, $\sigma = 0$, $\alpha = 1/24$, $\beta = 1/4$, and $t = 0$, where all standing moment, optimality, and step-size hypotheses of Theorem 1 and Lemma 28 hold and the inner product evaluates to $3 > 2$).
- **Repaired formalization**: `Papers.arxiv_2203_01744.nesterovPotential_H_inverse` ([`Operators.lean`](Papers/arxiv_2203_01744/Operators.lean)) and the generalized version `Papers.arxiv_2203_01744.nesterovPotential_H_inverse_general` ([`BiasVarianceBounds.lean`](Papers/arxiv_2203_01744/BiasVarianceBounds.lean)) prove the sharp bound $\le 2d$.

### 2. Literal Equality Instead of Loewner Inequality in Lemma 30 (`asgd.tex:1191-1197`)

- **Source statement**: Lemma 30 in Appendix D (`asgd.tex:1191-1197`) states
  $$\mathbf{P}_{\infty} \stackrel{\text{def}}{=} (\mathrm{Id} - \mathcal{T})^{-1} \circ \Xi \preccurlyeq 3 \cdot (\mathrm{Id} - \widetilde{\mathcal{T}})^{-1} \circ \Xi = \begin{bmatrix} 2\alpha(\beta\mathbf{H})^{-1} + (2\beta - 3\alpha)I & \alpha\beta^{-1}(2\beta - \alpha)I \\ \alpha\beta^{-1}(2\beta - \alpha)I & 2\alpha^2\beta^{-1}I \end{bmatrix}$$
  under $(\alpha + 2\beta)R^2 \le 1$ and $\alpha \le \frac{\beta}{2\tilde{\kappa}}$.
- **Discrepancy**: Lemma 29 in Appendix D (`asgd.tex:1096-1104`) proves only $(\mathrm{Id} - \widetilde{\mathcal{T}})^{-1} \circ \Xi \preccurlyeq \frac{1}{3}[\cdots]$ because the proof uses $4 - (\alpha + 2\beta)\lambda_i \ge 3$; whenever $(\alpha + 2\beta)\lambda_i < 1$, equality fails in $3 \cdot (\mathrm{Id} - \widetilde{\mathcal{T}})^{-1} \circ \Xi = [\cdots]$. The downstream proof (`asgd.tex:1250`) and variance lemmas rely only on the Loewner upper bound $\preccurlyeq$.
- **Compiling counterexample**: `Papers.arxiv_2203_01744.errata_lemma30_eq_counterexample` in [`OperatorInverses.lean`](Papers/arxiv_2203_01744/OperatorInverses.lean), instantiated at $d = 1$ with a Dirac point mass at $a_0 = 1$ ($b_0 = 0$, $x_* = 0$, $\sigma = 0$, $R = \tilde{\kappa} = 1$, $\alpha = 1/8$, $\beta = 1/4$), where all standing hypotheses hold and the $(2, 2)$-entry of $3 \cdot (\mathrm{Id} - \widetilde{\mathcal{T}})^{-1} \circ \Xi$ differs strictly from $2\alpha^2\beta^{-1}$.
- **Repaired formalization**: `Papers.arxiv_2203_01744.invOneSubOpT_xiMat_le_xiInvBound` ([`OperatorInverses.lean`](Papers/arxiv_2203_01744/OperatorInverses.lean)) establishes $(\mathrm{Id} - \mathcal{T})^{-1} \circ \Xi \preccurlyeq 3(\mathrm{Id} - \widetilde{\mathcal{T}})^{-1} \circ \Xi \preccurlyeq \Xi_{\mathrm{inv}}$.

### 3. Missing Spectral Step-Size Bound in Mini-Batch Lemma 15 and Mini-Batch Theorem 1 (`asgd.tex:329-348`, `acceleration.tex:581-586`)

- **Source statement**: Mini-batch Lemma 15 in Appendix A.4 (`asgd.tex:329-341`) and the mini-batch extension of Theorem 1 (`acceleration.tex:581-586`, `asgd.tex:347`) state their bounds under $0 < \alpha, \beta < 1/L$ (or $\le 1/L$), $(\alpha + 2\beta)R^2 \le b$, and $\alpha \le \frac{b\beta}{2\tilde{\kappa}}$. (Throughout the Lean formalization, the integer batch size denoted $b$ in the paper is named `m` with `hm : 0 < m`, to avoid colliding with the response labels `b`.)
- **Discrepancy**: The proof (`asgd.tex:344`) invokes Lemmas 33–34 (`asgd.tex:1378-1612`), which depend on Lemma 29 (`asgd.tex:1097`) and its step-size hypothesis $(\alpha + 2\beta)L < 1$ (or $(\alpha + 2\beta)\mathbf{H} \preccurlyeq I$) so that $4 - (\alpha + 2\beta)\lambda_i \ge 3$ for every eigenvalue $\lambda_i$ of $\mathbf{H}$. For batch sizes $b > 1$, the stated conditions $0 < \alpha, \beta < 1/L$ and $(\alpha + 2\beta)R^2 \le b$ do not imply $(\alpha + 2\beta)\mathbf{H} \preccurlyeq I$, and both almost-eigenvector inequalities in Lemma 15 can fail.
- **Compiling counterexample**: `Papers.arxiv_2203_01744.errata_lemma15_minibatch_counterexample` in [`OperatorInverses.lean`](Papers/arxiv_2203_01744/OperatorInverses.lean), instantiated at $d = 1$, batch size $m = 9$ (standing for $b = 9$), $b_0 = 0$, $x_* = 0$, $\sigma = 0$, $L = 1$, $R = 2$, $\tilde{\kappa} = 4$, and $\alpha = \beta = 3/4 < 1/L$ (satisfying $(\alpha + 2\beta)R^2 = 9 \le m$ and $\alpha \le \beta m / (2\tilde{\kappa})$), where both $\mathcal{M}_{mb} \circ (\mathrm{Id} - \widetilde{\mathcal{T}})^{-1} \circ \Xi \preccurlyeq \frac{2}{3}\Xi$ and $\mathcal{M}_{mb}^\top \circ (\mathrm{Id} - \widetilde{\mathcal{T}}^\top)^{-1} \circ \Upsilon \preccurlyeq \frac{2}{3}\Upsilon$ fail.
- **Repaired formalization**: `Papers.arxiv_2203_01744.almost_eigen_operators_minibatch` ([`OperatorInverses.lean`](Papers/arxiv_2203_01744/OperatorInverses.lean)), `Papers.arxiv_2203_01744.theorem_minibatch_main`, and `Papers.arxiv_2203_01744.corollary_minibatch_main` ([`MainTheorems.lean`](Papers/arxiv_2203_01744/MainTheorems.lean)) include the exact spectral step-size hypothesis $(\alpha + 2\beta)\mathbf{H} \preccurlyeq I$ (which is automatically implied by $b L \le R^2$ in `corollary_minibatch_main`).
