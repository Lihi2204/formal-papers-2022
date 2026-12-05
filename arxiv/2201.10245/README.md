# On Uniform Boundedness Properties of SGD and its Momentum Variants (`arXiv:2201.10245v1`)

Lean 4 formalization of Xiaoyu Wang and Mikael Johansson, *On Uniform Boundedness Properties of SGD and its Momentum Variants* (`arXiv:2201.10245v1`, `main_extension.tex`).

**Scope summary:** All sound definitions, lemmas, self-contained applications (all neural-network, least-squares, $\ell_2$-regularized, phase-retrieval, heavy-tailed MLE, Blake–Zisserman MLE, exterior-regularizer, log-quadratic/power-tail, and $\ell_1$-logistic regression models; the two one-sentence literature references to Mou et al., Gaussian mixture models at `main_extension.tex:415–416` and Bayesian logistic regression at `main_extension.tex:566`, cite external works without defining their models or universal constant $c_1$ in `main_extension.tex`), and theorems across Sections 2–3 and Appendices A, B, D, and E, together with the valid results in Section 4 and Appendix C (`rem:general:dissipative`, `mom:lem2:1`, and the exponential-decay case of `mom:general:decaying`, proved uniformly in $n \in \mathbb{N}$ for fixed horizon parameter $T$), are proved in Lean 4 solely under standard Lean axioms. For the four irreparably false uniform-boundedness theorems in Section 4 under subquadratic generalized $R$-dissipativity (`thm:general:sgd`, `mom:general:const`, the polynomial-decay bullet of `mom:general:decaying`, and `mom:general:bandwidth`), this package commits standard-Lean-axiom refutations under all standing and local hypotheses together with standing-hypothesis non-vacuity witnesses (see `## Refuted Key Results` and `## Formalization Notes` below).

## Source & Attribution

- **Title**: *On Uniform Boundedness Properties of SGD and its Momentum Variants*
- **Author(s)**: Xiaoyu Wang, Mikael Johansson
- **Copyright**: Copyright © 2022 Xiaoyu Wang, Mikael Johansson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.10245 (`arXiv:2201.10245v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

Under the paper's standing and local hypotheses in Section 4 (`main_extension.tex:527–657`, `arXiv:2201.10245v1`), the smooth $1$-dissipative objective $f(x) = \sqrt{1 + x^2} - 1$ ($L = 1$, $p = 1$, $\theta_1 = 1/2$, $\theta_2 = 0$, $R = 1$, $\tau = 0$, $\theta_3 = 1$) coupled with an unbiased finite-variance ($\rho = 0$, $\sigma = 1$) heavy-tailed stochastic gradient oracle produces diverging second moments $\sup_n \mathbb{E}[\|x_n - x^{\ast}\|^2] = \infty$. In Appendix C (`main_extension.tex:1330–1369`), the proof relies on an invalid reverse-Jensen step comparing $\mathbb{E}[\|x_k - x^{\ast}\|^p]$ with $(\mathbb{E}[\|x_k - x^{\ast}\|^2])^{p/2}$ for $p < 2$, where $t \mapsto t^{p/2}$ is concave rather than convex.

- **Theorem `thm:general:sgd` (`main_extension.tex:622–631`, `arXiv:2201.10245v1`)** — Refuted by `Papers.arxiv_2201_10245.refute_thm_general_sgd_literal` (refuting the literal `\min` bound at $n = 1$) and `Papers.arxiv_2201_10245.refute_thm_general_sgd` (refuting any uniform second-moment bound $\sup_n \mathbb{E}[\|x_n - x^{\ast}\|^2] < \infty$). Non-vacuity witness for standing hypotheses: `Papers.arxiv_2201_10245.nonvacuity_generalized_dissipative_sgd`. Downstream dependents: none beyond the refuted theorem itself.
- **Theorem `mom:general:const` (`main_extension.tex:637–643`, `arXiv:2201.10245v1`)** — Refuted by `Papers.arxiv_2201_10245.refute_mom_general_const` (with $\beta = 1/2$ and constant step-size $\eta = 1/2 \le 3/5$). Non-vacuity witness for standing hypotheses: `Papers.arxiv_2201_10245.nonvacuity_generalized_dissipative_momentum`. Downstream dependents: only the constant-mode case of `mom:general:bandwidth`, which is independently refuted below.
- **Theorem `mom:general:decaying`, polynomial-decay bullet (`main_extension.tex:647–650`, `arXiv:2201.10245v1`)** — Refuted by `Papers.arxiv_2201_10245.refute_mom_general_decaying_poly` (with $\beta = 1/2$, $q = 1/8 \in (0, 1]$, and $\eta_1 = 1/4 \le 3/10$). Non-vacuity witness for standing hypotheses: `Papers.arxiv_2201_10245.nonvacuity_generalized_dissipative_momentum`. Downstream dependents: only the polynomial-decay mode of `mom:general:bandwidth`, which is independently refuted below. The sound exponential-decay bullet (`main_extension.tex:651`) holds uniformly over all $n \in \mathbb{N}$ for any fixed horizon parameter $T$ (with $T$-dependent constants $C_1, C_2$, proved as `Papers.arxiv_2201_10245.mom_general_decaying_exp`).
- **Theorem `mom:general:bandwidth` (`main_extension.tex:655–657`, `arXiv:2201.10245v1`)** — Refuted by `Papers.arxiv_2201_10245.refute_mom_general_bandwidth_all_iter` (all-iteration `∀ n : ℕ` wording) and `Papers.arxiv_2201_10245.refute_mom_general_bandwidth_uniform_horizon` (no horizon-independent bound over `n ≤ stageStart S N`). Non-vacuity witness for standing hypotheses: `Papers.arxiv_2201_10245.nonvacuity_generalized_dissipative_momentum`. Downstream dependents: none.

## Formalization Notes

The following discrepancies in `main_extension.tex` (`arXiv:2201.10245v1`) were identified and addressed formally:

1. **Localized $R$-dissipativity and multiplicative variance factor in `thm:sgd:general` (`main_extension.tex:441, 711, 716`, `arXiv:2201.10245v1`)**:
   - In the proof step at `main_extension.tex:711`, the multiplicative noise factor $(1 + \rho)$ on $L^2 r^2$ is omitted, and at `main_extension.tex:716`, the condition $\mathbb{E}[\|x_n - x^{\ast}\|^2] > R^2$ does not imply $\|x_n - x^{\ast}\| \ge R$ almost surely.
   - `Papers.arxiv_2201_10245.erratum_thm_sgd_general_counterexample` proves (on a smooth $R$-dissipative objective with strict global minimizer $x^{\ast} = 0$ and $\nabla f(0) = 0$) that the literal bound in `main_extension.tex:441` fails when $R > 0$.
   - Combining $R$-dissipativity with $L$-smoothness yields global dissipativity with effective offset $\theta_2^{\mathrm{eff}} = \theta_2 + (\theta_1 + L) R^2$; `Papers.arxiv_2201_10245.thm_sgd_general` proves the sharp repaired uniform bound, and `Papers.arxiv_2201_10245.thm_sgd_general_zero_rho` recovers the literal bound when $R = 0$ and $\rho = 0$.

2. **Missing factor of $2$ on $\theta_2$ in Appendix E (`thm:sgd:1`, `main_extension.tex:1887, 1905`, `arXiv:2201.10245v1`)**:
   - Expanding $-2 \eta_k \langle \nabla f(x_k), x_k - x^{\ast} \rangle$ produces $+2 \theta_2 \eta_k$ rather than $+\theta_2 \eta_k$.
   - `Papers.arxiv_2201_10245.erratum_thm_sgd_1_factor_two_counterexample` refutes the literal $+\theta_2 \eta_k$ inequality on a smooth $0$-dissipative objective with strict global minimizer $x^{\ast} = 0$ and $\nabla f(0) = 0$, and `Papers.arxiv_2201_10245.thm_sgd_1` (along with its constant, exponential, polynomial, and bandwidth corollaries) proves the repaired $+2 \theta_2 \eta_k$ version.

3. **Incompatible upper and lower bounds on $\eta_1$ in `thm:mom:decay` (1) (`main_extension.tex:505–507`, `arXiv:2201.10245v1`)**:
   - Under $L$-smoothness and $R$-dissipativity on any nontrivial real inner product space, $\theta_1 \le L$, so the standing step-size upper bound $\eta_{\mathrm{ub}} \le \theta_1 / (2 (\rho + 1) (1 + (1 - \beta)^2) L^2)$ is strictly smaller than the polynomial lower bound $2 / \theta_1$ at $k = 1$.
   - `Papers.arxiv_2201_10245.erratum_thm_mom_decay_poly_threshold_incompatible` proves $\eta_{\mathrm{ub}} < 2 / \theta_1$ and hence that no $\eta_1$ satisfies both bounds simultaneously.
   - `Papers.arxiv_2201_10245.thm_mom_decay_poly` establishes the strictly stronger theorem requiring only $\eta_1 \ge 2 / \theta_1$ and $r \in (0, 1]$ (without demanding $\eta_1 \le \eta_{\mathrm{ub}}$ at $k = 1$), handling the finite burn-in steps until $\eta_k \le \eta_{\mathrm{ub}}$ via explicit one-step jump bounds before applying the Lyapunov drift induction.
   - In Appendix B, `lem:mom:1` (`main_extension.tex:788` vs. proof `main_extension.tex:812`) prints `=` without the factor `2` in its display statement while proving `≤` with factor `2`; `Papers.arxiv_2201_10245.lem_mom_1` formalizes the proved inequality of `main_extension.tex:812`.

4. **Missing square on $G$ in the $\ell_2$-regularized application (`main_extension.tex:364–366`, `arXiv:2201.10245v1`)**:
   - Young's inequality gives $\langle x, \nabla f(x) + \lambda x \rangle \ge (\lambda / 2) \|x\|^2 - G^2 / (2 \lambda)$, whereas `main_extension.tex:366` prints $\theta_2 = G / (2 \lambda)$ (and line 364 omits the $1/2$ factor on $\lambda \|x\|^2$ used in line 370).
   - `Papers.arxiv_2201_10245.erratum_l2_regularized_theta2_counterexample` refutes $\theta_2 = G / (2 \lambda)$ for $G = 16, \lambda = 1$ (on $f(x) = 16(1 - \cos x)$ with global minimizer $x^{\ast} = 0$), and `Papers.arxiv_2201_10245.app_l2_regularized_origin` / `app_l2_regularized` prove the sharp $G^2 / (2 \lambda)$ bound.

5. **Extra $1/n$ factor on $\lambda^2 d$ in $\ell_1$-regularized logistic regression (`main_extension.tex:569`, `arXiv:2201.10245v1`)**:
   - The subgradient norm squared of $\frac{1}{n} \sum_{i=1}^n \log(1 + e^{-b_i a_i^\top x}) + \lambda \|x\|_1$ satisfies $\|\partial f(x)\|^2 \le \frac{2}{n} \sum_{i=1}^n \|a_i\|^2 + 2 \lambda^2 d$, whereas `main_extension.tex:569` scales $\lambda^2 d$ by $1/n$.
   - `Papers.arxiv_2201_10245.erratum_logistic_l1_theta3_counterexample` refutes the $1/n$-scaled constant for $n = 5$ ($d = 1, \lambda = 1$), and `Papers.arxiv_2201_10245.app_logistic_l1_tau_growth` proves the sharp bound.

6. **Section 4 subquadratic uniform-boundedness theorems (`main_extension.tex:622–657`, `arXiv:2201.10245v1`)**:
   - In Appendix C (`main_extension.tex:1330–1369`), the proof relies on an invalid reverse-Jensen inequality comparing $\mathbb{E}[\|x_k - x^{\ast}\|^p]$ with $(\mathbb{E}[\|x_k - x^{\ast}\|^2])^{p/2}$ for $p < 2$. On the smooth $1$-dissipative objective $f(x) = \sqrt{1 + x^2} - 1$ with an unbiased finite-variance heavy-tailed stochastic gradient oracle, all four uniform-boundedness claims fail: `thm:general:sgd` is refuted by `Papers.arxiv_2201_10245.refute_thm_general_sgd_literal` and `Papers.arxiv_2201_10245.refute_thm_general_sgd`, `mom:general:const` by `Papers.arxiv_2201_10245.refute_mom_general_const`, the polynomial-decay bullet of `mom:general:decaying` by `Papers.arxiv_2201_10245.refute_mom_general_decaying_poly`, and `mom:general:bandwidth` by `Papers.arxiv_2201_10245.refute_mom_general_bandwidth_all_iter` and `Papers.arxiv_2201_10245.refute_mom_general_bandwidth_uniform_horizon` (with standing-hypothesis non-vacuity proved in `Papers.arxiv_2201_10245.nonvacuity_generalized_dissipative_sgd` and `Papers.arxiv_2201_10245.nonvacuity_generalized_dissipative_momentum`; see `## Refuted Key Results` above).

## Repository Structure & Source Map

### Shared `PaperLib/` Modules
- `PaperLib/Optimization/FirstOrder/Dissipativity.lean`: `Optimization.IsRDissipative`, `Optimization.IsDissipative`, `Optimization.IsGeneralizedRDissipative`, `Optimization.HasTauGrowthGrad`, `Optimization.HasTauGrowthGradOutside`, origin transfer, strong convexity, and $\theta_1 \le L$.
- `PaperLib/Probability/StochasticApproximation/StochasticGradient.lean`: `ProbabilityTheory.IsStochasticGradOracle`, `sgdIter`, `sgdMomentumVel`, `sgdMomentumIter`, martingale-difference noise, adaptedness, $L^2$ membership, and conditional/unconditional second-moment bounds.

### Paper Modules (`namespace Papers.arxiv_2201_10245`)
- `Papers/arxiv_2201_10245.lean`: Umbrella re-export module.
- `Papers/arxiv_2201_10245/Defs.lean`: Assumption 1 (`assump:gradient`), Definitions 1–4 (`assump:smooth`, `dissipative:assump`, `assump:dissipative:general`, `assump:grad:growth`), Remark 1 (`rem:dissipative`), algorithm recursions, and step-size schedules (`polyStep`, `linearStep`, `cosineStep`, `expStep`, `IsStageBandwidthStep`).
- `Papers/arxiv_2201_10245/SGDQuadratic.lean`: Lemma `lem:sgd:iter`, Theorem `thm:sgd:general` (repaired + zero-$\rho$/$R=0$ recovery + counterexample), Remark 5 (`thm_sgd_linear_growth_grad`), Appendix E Theorem `thm:sgd:1` and constant/exponential/polynomial/bandwidth corollaries (+ factor-of-2 counterexample).
- `Papers/arxiv_2201_10245/SGDMomentumQuadratic.lean`: Lemmas `lem:mom:1` and `lem:mom:2` (constant and decaying ratios) and the one-step Lyapunov drift inequality `momLyapunovDecay_one_step`.
- `Papers/arxiv_2201_10245/SGDMomentumSchedules.lean`: Theorem `thm:mom:const`, Theorem `thm:mom:decay` (1) (polynomial) and (4) (exponential), `erratum_thm_mom_decay_poly_threshold_incompatible`, and core Lyapunov induction and tail-growth lemmas.
- `Papers/arxiv_2201_10245/SGDMomentumBandwidth.lean`: Theorem `thm:mom:decay` (2) (linear) and (3) (cosine), Theorem `thm:mom:band` (general stage-wise bandwidth plus step-decay, polynomial, linear, and cosine stage modes), and `nonvacuity_mom_quadratic`.
- `Papers/arxiv_2201_10245/GeneralizedDissipative.lean`: Remark `rem:general:dissipative`, Lemma `mom:lem2:1`, and Theorem `mom:general:decaying` (exponential-decay bullet, uniformly in $n \in \mathbb{N}$ for fixed $T$).
- `Papers/arxiv_2201_10245/GeneralizedDissipativeRefutations.lean`: Standard-Lean-axiom refutations of `thm:general:sgd`, `mom:general:const`, `mom:general:decaying` (polynomial bullet), and `mom:general:bandwidth`, plus standing-hypothesis non-vacuity witnesses.
- `Papers/arxiv_2201_10245/ApplicationsModels.lean`: 2-layer ReLU/sigmoid, 3-layer ReLU, and $S$-layer $\ell_2$/$\ell_1$ neural-network models (Sections 3.1, 4.1, Appendix D) and `nonvacuous_neural_network_models`.
- `Papers/arxiv_2201_10245/Applications.lean`: Least squares, $\ell_2$-regularized problems, phase retrieval, heavy-tailed and Blake–Zisserman MLE, exterior regularizers (Remark 3), Section 4 canonical log/power tails, $\ell_1$-regularized logistic regression, `nonvacuous_applications`, and `nonvacuity_sgd_quadratic`.

## Indexing Convention

One-based paper iteration $k \in \{1, 2, \dots\}$ corresponds to zero-based `n : ℕ` via $k = n + 1$.
