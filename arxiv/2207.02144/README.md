# Bayesian Model Selection for Multilevel Models Using Integrated Likelihoods (`arXiv:2207.02144v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, analytical marginalization derivations, model reparameterizations, moment identities, posterior distance formulas, and covariance positive-definiteness results in Tom Edinburgh, Ari Ercole, and Stephen J. Eglen, *Bayesian model selection for multilevel models using integrated likelihoods* (`arXiv:2207.02144v3`, 2022), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Bayesian model selection for multilevel models using integrated likelihoods*
- **Author(s)**: Tom Edinburgh, Ari Ercole, Stephen J. Eglen
- **Copyright**: Copyright © 2022 Tom Edinburgh, Ari Ercole, Stephen J. Eglen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.02144 (`arXiv:2207.02144v3`); arXiv stat.ME (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All analytical derivations and mathematical definitions across Sections 2–4 of `main.tex` (`arXiv:2207.02144v3`) are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 2 (Methods)**: Gaussian linear model likelihood, integrated likelihood, model evidence, AIC, and Bayes factor (`§2.1`), with the prior-mean observation translation counterexample and repair; closed-form linear integrated likelihood, log integrated likelihood, and conjugate Gaussian posterior density (`§2.2`); conjugate normal-inverse-gamma posterior, conditional log integrated likelihood, joint conjugacy factorization, and closed-form log model evidence (`§2.3`); group-covariate absorption reduction from `eq:mm0` to `eq:mm1` (`§2.1`) and two-stage Gaussian marginalization (`§2.4`); and general varying-slopes-and-intercepts multilevel model marginalization (`eq:mm2`, `eq:mm2_sol`) via group-level precision and Schur-complement population precision (`§2.1`, `§2.5`).
- **Section 3 (Simulation study)**: Prophet piecewise-linear and Fourier basis identity, Dirichlet group-weight probability measure and exact expectation (with counterexample at $J = 15$ to the printed $(j+1)/J^2$ formula), unit-interval centering of the 4-component group-varying covariates $z(t)$, symmetric positive definiteness of all simulation and prior covariance matrices ($S_1$, $\Sigma_1$, $S$, $\Sigma$, and the $4 \times 4$ tridiagonal $S_h$), inverse-gamma and normal-inverse-gamma variance expectations, sample covariance positive semidefiniteness, and posterior Mahalanobis distance identities.
- **Section 4 (Minnesota radon contamination)**: Binary floor indicator identities, exact linear/multilevel reparameterizations for all six models $\mathcal{M}_0, \dots, \mathcal{M}_5$, intercept redundancy and county-level uranium collinearity in $\mathcal{M}_2$, empty-cell column pruning and reduced-dimension embedding in $\mathcal{M}_3$, and positive definiteness of the $2 \times 2$ random-effects covariance in $\mathcal{M}_5$.

Numerical outputs from Python Sequential Monte Carlo (SMC) runs in Tables 1–2 and empirical plots in Figure 1 and Supplementary Figures 1–6 are computational experiments on finite random draws and external dataset measurements rather than analytical theorem claims.

## Formalization Notes

In `main.tex` (`arXiv:2207.02144v3`), two statements contain sign or normalization discrepancies that are disproved on genuine carriers and sharply repaired under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), alongside two minor notational slips:

1. **Prior Mean Translation (`main.tex`, Section 2.1, line 54)**:
   - **Statement in source**: To eliminate a nonzero prior mean $\mu$ from the linear model $y_i = \beta^T x_i + \epsilon_i$, $\beta \sim \mathcal{N}(\mu, \Sigma)$, the text writes the data translation $y_{ij} \mapsto y_{ij}' = y_{ij} + \mu^T x_{ij}$.
   - **Counterexample**: Adding $+\mu^T x_i$ rather than subtracting $\mu^T x_i$ shifts the regression residual from $(y_i - \beta^T x_i)$ to $(y_i - (\beta - \mu)^T x_i) + 2\mu^T x_i$, altering the integrated likelihood. On `EuclideanSpace ℝ (Fin 1)` with `x _ = ![1]`, `y _ = 1`, `μ = ![1]`, `cov = 1` (`cov.PosDef`), and `σ2 = 1 > 0`, `Papers.arxiv_2207_02144.erratum_priorMeanTranslation` (`Papers/arxiv_2207_02144/LinearModel.lean`) proves `linearIntegratedLikelihood x (fun i ↦ y i + ⟪μ, x i⟫) 0 cov σ2 ≠ linearIntegratedLikelihood x y μ cov σ2`.
   - **Sharp repair**: Translating observations via $y_i' = y_i - \langle \mu, x_i\rangle$ preserves both the likelihood under $\beta \mapsto \beta - \mu$ (`Papers.arxiv_2207_02144.linearLikelihood_sub_mean_translate`) and the integrated likelihood under the zero-mean prior $\mathcal{N}(0, \Sigma)$ (`Papers.arxiv_2207_02144.linearIntegratedLikelihood_sub_mean_translate`).

2. **Dirichlet Group-Weight Marginal Expectation (`main.tex`, Section 3, line 249)**:
   - **Statement in source**: For $J$ groups and Dirichlet concentration vector $\alpha = (2, \dots, J + 1)$ (so $\alpha_j = j + 1$ for 1-based $j \in \{1, \dots, J\}$), the text states $\mathbb{E}[p_j] = (j + 1) / J^2$.
   - **Counterexample**: The total concentration is $\sum_{k=1}^J (k + 1) = J(J + 3) / 2$ (`Papers.arxiv_2207_02144.sum_simDirichletAlpha`), which equals $J^2$ only when $J = 3$. At the simulation setting $J = 15$, `Papers.arxiv_2207_02144.erratum_simDirichlet_expectation` (`Papers/arxiv_2207_02144/SimulationAndRadon.lean`) establishes that `dirichletMeasure (simDirichletAlpha 15)` is a probability measure (`IsProbabilityMeasure`) whose expectation on the first group (0-indexed `0 : Fin 15`, i.e. 1-based $j = 1$ with $\alpha_1 = 2$) is $2 / 135$, whereas $(1 + 1) / 15^2 = 2 / 225$.
   - **Sharp repair**: For any group count $J$ and 0-indexed `j : Fin J` (representing 1-based index $j.\mathrm{val} + 1$ with concentration $j.\mathrm{val} + 2$), the exact expectation under `dirichletMeasure (simDirichletAlpha J)` is $\frac{j.\mathrm{val} + 2}{J(J + 3) / 2}$ (`Papers.arxiv_2207_02144.integral_eval_simDirichlet`).

3. **Dimension of $\mathbb{E}[z_{ij}]$ (`main.tex`, Section 3, line 259)**: The vector $z_{ij} \in \mathbb{R}^4$ has four components $(1, t_{ij} - 0.5, \max(t_{ij} - 0.4, 0) - 0.18, \max(t_{ij} - 0.8, 0) - 0.02)$, so its unit-interval expectation is $(1, 0, 0, 0)$ (`integral_simGroupCovariates_eq`) rather than the printed 3-tuple $(1, 0, 0)$.

4. **Fourth random-effect variance parameter in $\mathcal{M}_2$ (`main.tex`, Section 3, line 316)**: The prior listing prints $\sigma^2_{\nu,1}, \sigma^2_{\nu,2}, \sigma^2_{\nu,3} \sim \mathcal{IG}(3, 0.1)$ while the $4 \times 4$ matrix $\Sigma_\eta$ on line 317 also includes $\sigma^2_{\nu,4}$ (`simGroupCov4`, `posDef_simGroupCov4`).

## Module Structure

- [`Papers/arxiv_2207_02144.lean`](Papers/arxiv_2207_02144/): root module importing all paper submodules.
- [`Papers/arxiv_2207_02144/LinearModel.lean`](Papers/arxiv_2207_02144/LinearModel.lean): master Gaussian quadratic integral (`integral_exp_neg_quad_add_inner`), Section 2.1 definitions, Section 2.2 closed-form integrated likelihood (`linearIntegratedLikelihood_eq_closedForm`, `log_linearIntegratedLikelihood_eq_closedForm`), Bayes posterior (`continuousBayesPosterior_linearLikelihood`), and mean-translation counterexample and repair (`erratum_priorMeanTranslation`, `linearIntegratedLikelihood_sub_mean_translate`).
- [`Papers/arxiv_2207_02144/NormalInverseGammaLinear.lean`](Papers/arxiv_2207_02144/NormalInverseGammaLinear.lean): Section 2.3 conjugate normal-inverse-gamma posterior hyperparameters, conditional log integrated likelihood (`log_linearIntegratedLikelihood_nig_cond`), joint conjugacy (`nig_joint_conjugacy_density`), and closed-form model evidence (`nig_marginalLikelihood_eq_closedForm`, `log_nig_marginalLikelihood_eq_closedForm`, `log_nig_marginalLikelihood_zero_mean_eq_closedForm`).
- [`Papers/arxiv_2207_02144/SimpleMultilevel.lean`](Papers/arxiv_2207_02144/SimpleMultilevel.lean): Section 2.1 absorption reduction (`twoLevelMean_eq_simpleMMMean`, `posDef_absorbedCov`) and Section 2.4 two-stage closed-form integrated likelihood (`simpleMM_group_integral`, `posDef_simpleMMPostPrecision`, `simpleMMIntegratedLikelihood_eq_closedForm`, `log_simpleMMIntegratedLikelihood_eq_closedForm`).
- [`Papers/arxiv_2207_02144/GeneralMultilevel.lean`](Papers/arxiv_2207_02144/GeneralMultilevel.lean): Section 2.1 and Section 2.5 general multilevel model marginalization (`posDef_genMMGroupPostPrecision`, `genMM_group_integral`, `posDef_genMMPostPrecision`, `genMMIntegratedLikelihood_eq_closedForm`, `log_genMMIntegratedLikelihood_eq_closedForm`).
- [`Papers/arxiv_2207_02144/SimulationAndRadon.lean`](Papers/arxiv_2207_02144/SimulationAndRadon.lean): Section 3 simulation study setup and Section 4 Minnesota radon model parameterizations $\mathcal{M}_0, \dots, \mathcal{M}_5$.

## Main Results

| Source Result (`main.tex`) | Lean Declaration (`namespace Papers.arxiv_2207_02144`) |
| :--- | :--- |
| Linear model & selection criteria (`§2.1`, `eq:lm`) | `linearLikelihood`, `linearIntegratedLikelihood`, `linearModelEvidence`, `akaikeIC`, `bayesFactor`, `logBayesFactor` |
| Prior mean translation repair & counterexample (`§2.1`, line 54) | `linearLikelihood_sub_mean_translate`, `linearIntegratedLikelihood_sub_mean_translate`, `erratum_priorMeanTranslation` |
| Linear model integrated likelihood (`§2.2`, `eq:mu_tilde`, `eq:mm0_sol`) | `posDef_linearPostPrecision`, `linearIntegratedLikelihood_eq_closedForm`, `log_linearIntegratedLikelihood_eq_closedForm`, `continuousBayesPosterior_linearLikelihood` |
| Normal-inverse-gamma conjugate model evidence (`§2.3`) | `posDef_nigPostPrecision`, `nigPostScale_pos`, `log_linearIntegratedLikelihood_nig_cond`, `nig_joint_conjugacy_density`, `nig_marginalLikelihood_eq_closedForm`, `log_nig_marginalLikelihood_eq_closedForm`, `log_nig_marginalLikelihood_zero_mean_eq_closedForm` |
| Multilevel absorption reduction (`§2.1`, `eq:mm0` to `eq:mm1`) | `twoLevelMean_eq_simpleMMMean`, `posDef_absorbedCov` |
| Simple multilevel integrated likelihood (`§2.4`, `eq:mm1_sol`) | `simpleMM_group_integral`, `posDef_simpleMMPostPrecision`, `simpleMMIntegratedLikelihood_eq_closedForm`, `log_simpleMMIntegratedLikelihood_eq_closedForm` |
| General multilevel integrated likelihood (`§2.5`, `eq:mm2_sol`) | `posDef_genMMGroupPostPrecision`, `genMM_group_integral`, `posDef_genMMPostPrecision`, `genMMIntegratedLikelihood_eq_closedForm`, `log_genMMIntegratedLikelihood_eq_closedForm` |
| Prophet basis & Dirichlet group weights (`§3`) | `prophetTrend_eq_indicator`, `prophet_mean_eq_inner`, `isProbabilityMeasure_simDirichlet`, `integral_eval_simDirichlet`, `erratum_simDirichlet_expectation` |
| Simulation covariates, covariances, variances & Mahalanobis metrics (`§3`) | `integral_simGroupCovariates_eq`, `posDef_simCovS1`, `posDef_simPriorCov1`, `posDef_blockDiagonal`, `posDef_simCovS`, `posDef_simPriorCov`, `posDef_simGroupCov4`, `sim_inverseGamma_expectations`, `sim_nig_prior_variance_scale`, `mahalanobisDist_eq_zero_iff`, `posSemidef_sampleCov`, `marginalMahalanobisDist_linearModel_sq` |
| Minnesota radon models $\mathcal{M}_0$–$\mathcal{M}_5$ (`§4`) | `binary_floor_indicator_eq`, `radonM0_eq`, `radonM1_eq`, `radonM2_eq`, `radonM2_uranium_collinear`, `radonM2_intercept_collinear`, `radonM3_eq`, `radonM3_empty_firstFloor_invariance`, `radonM3_pruned_eq`, `radonM4_eq`, `radonM5_eq`, `posDef_radonM5GroupCov` |
