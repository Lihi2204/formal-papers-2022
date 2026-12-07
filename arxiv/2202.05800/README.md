# SHED: Incremental Hessian Eigenvector Sharing for Federated Learning (`arXiv:2202.05800v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory of **SHED** (*Sharing Hessian Eigenvectors for Distributed learning*), a communication-efficient Newton-type algorithm for federated optimization based on incremental spectral Hessian approximations and sporadic Hessian renewals.

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing the compiled LaTeX source of **Nicolò Dal Fabbro, Subhrakanti Dey, Michele Rossi, and Luca Schenato**, *"SHED: A Newton-type algorithm for federated learning based on incremental Hessian eigenvector sharing"*, `arXiv:2202.05800v2` (`newMain_2.tex`). For each item, the Lean 4 development includes both a counterexample to the literal phrasing on intended-domain carriers satisfying the paper's standing assumptions and a proof of the amended statement under standard Lean axioms.

---

### 1. Boundary Values $q_t = 0$ and $q_t = n$ in Centralized Least-Squares Optimality

- **Source location (`arXiv:2202.05800v2`)**: `JMLR/section_3.tex`, lines 28–63, Theorem 1.
- **Note**: Line 34 quantifies over $q_t \in \{0, 1, \dots, n\}$ and states that the optimal contraction factor $r_t^* = 1 - \lambda_n / \rho_t^*$ is achieved if and only if $(\rho_t, \eta_t) \in \mathcal{S}^* = \{(\rho_t, \eta_t) : \rho_t \in [\lambda_n, \lambda_{q_t+1}],\, \eta_t = 2\rho_t / (\lambda_{q_t+1} + \lambda_n)\}$ (whereas the proof at line 56 writes $q_t \in \{1, \dots, n\}$).
  - At $q_t = 0$ ($\rho_t > 0$), no leading eigenvalues are retained ($\hat{\mathbf{H}}_t = \rho_t \mathbf{I}$), so the step matrix $\mathbf{I} - (\eta_t / \rho_t)\mathbf{H}_{LS}$ depends only on the ratio $\eta_t / \rho_t$; consequently $r(\rho_t, \eta_t, 0) = r^*(0)$ holds for every $\rho_t > 0$ along $\eta_t = 2\rho_t / (\lambda_1 + \lambda_n)$, including $\rho_t \notin [\lambda_n, \lambda_1]$.
  - At $q_t = n$, $\hat{\mathbf{H}}_t = \mathbf{H}_{LS}$ is independent of $\rho_t$, so $r(\rho_t, \eta_t, n) = |1 - \eta_t| = 0 = r^*(n)$ holds if and only if $\eta_t = 1$, without restricting $\rho_t$.
- **Lean counterexamples**: `Papers.arxiv_2202_05800.lsRate_witnessMat2D_zero_counterexample` ($q = 0, \rho = 10, \eta = 20/7$ on the non-diagonal $2 \times 2$ positive-definite matrix `witnessMat2D` with eigenvalues $6$ and $1$) and `Papers.arxiv_2202_05800.lsRate_witnessMat2D_two_counterexample` ($q = 2, \rho = 10, \eta = 1$) in `Papers/arxiv_2202_05800/LeastSquares.lean`.
- **Amended statements**: Sufficiency holds for all $q_t \in \mathbb{N}$ (`lsRate_eq_lsBestRate_of_mem`); the two-sided equivalence with $(\rho_t, \eta_t) \in \mathcal{S}^*$ holds sharply for $1 \le q_t < n$ (`lsRate_eq_lsBestRate_iff`), accompanied by exact boundary characterizations at $q_t = 0$ (`lsRate_zero_eq_lsBestRate_zero_iff`) and $n \le q_t$ (`lsRate_eq_zero_iff_of_le`).

---

### 2. Head-Eigenvalue Constraint $\eta_t \le 1$ in Federated Least-Squares Armijo Sufficiency

- **Source location (`arXiv:2202.05800v2`)**: `JMLR/section_4.tex`, lines 22–52, Lemma 4 (sufficient step-size condition).
- **Note**: For unconstrained positive parameters $\rho_t^{(i)} > 0$, Lemma 4 proposes $\eta_t = \min_{i=1,\dots,M} \rho_t^{(i)} / \lambda_{q_t^{(i)}+1}^{(i)}$ as a sufficient step size for the Armijo–Goldstein condition. In the proof (`JMLR/section_4.tex`, line 50), the retained head diagonal entries ($j \le q_t^{(i)}$) of $\hat{\boldsymbol{\Lambda}}_t^{(i)} - \eta_t \boldsymbol{\Lambda}_t^{(i)}$ equal $(1 - \eta_t)\lambda_j^{(i)}$, which are nonnegative if and only if $\eta_t \le 1$. When $\rho_t^{(i)} \le \lambda_{q_t^{(i)}+1}^{(i)}$ (which holds for both $\rho_t^{(i)*}$ in Algorithm 1 and $\hat{\rho}_t^{(i)}$ in Algorithm 2), $\eta_t \le 1$ is automatic; when $\rho_t^{(i)} > \lambda_{q_t^{(i)}+1}^{(i)}$ and $q_t^{(i)} \ge 1$, the proposed step-size formula yields $\eta_t > 1$ and can violate the Armijo–Goldstein condition for every $\alpha \in (0, 1/2)$.
- **Lean counterexample**: `Papers.arxiv_2202_05800.armijoLS_rho_gt_tailEig_counterexample` ($M = 1, n = 2$, `H 0 = witnessMat2D` with eigenvalues $6$ and $1$, $q_0 = 1$, $\rho_0 = 3 > 1$, so $\eta_t = 3$, failing `armijoCond` along the top eigenmode for all $\alpha \in (0, 1/2)$) in `Papers/arxiv_2202_05800/LineSearchPeriodic.lean`.
- **Amended statements**: `Papers.arxiv_2202_05800.armijoCond_lsArmijoStepCandidate` proves the Lemma 4 step-size condition under the algorithm's standing bound $0 < \rho_t^{(i)} \le \lambda_{q_t^{(i)}+1}^{(i)}$, and `Papers.arxiv_2202_05800.armijoCond_fedLSApprox_of_step` proves the general sufficient condition adding $\eta_t \le 1$ whenever $q_t^{(i)} \ge 1$.

---

### 3. Backtracking Contraction Factor $\beta$ in Federated Least Squares under $\rho_t^{(i)} = \rho_t^{(i)*}$

- **Source location (`arXiv:2202.05800v2`)**: `JMLR/section_4.tex`, lines 53–58, Corollary 5 (first sentence).
- **Note**: Choosing $\rho_t^{(i)} = \rho_t^{(i)*}$, every fixed step size $\eta \in (0, 1/2]$ satisfies the Armijo–Goldstein condition because $\rho_t^{(i)*} / \lambda_{q_t^{(i)}+1}^{(i)} > 1/2$. However, the backtracking line-search algorithm restricts candidates to the geometric grid $\{\beta^k\}_{k \ge 0}$ for $\beta \in (0, 1)$. Unless $1/2 = \beta^m$ for some $m \in \mathbb{N}$ (for instance $\beta = 1/2$) or an earlier iterate is accepted, the first grid point below the acceptance threshold can land in $(\beta / 2, 1/2)$ rather than $[1/2, 1]$.
- **Lean counterexample**: `Papers.arxiv_2202_05800.armijoBacktracking_lsRhoStar_lt_half_counterexample` ($M = 1, n = 3$, non-diagonal $3 \times 3$ positive-definite matrix `witnessMat3D` with eigenvalues $100, 100, 1$, $q_0 = 1$, $\alpha = 45/100$, $\beta = 3/5$, where backtracking rejects $k = 0, 1$ and returns $\bar{\eta}_t = 9/25 < 1/2$) in `Papers/arxiv_2202_05800/LineSearchPeriodic.lean`.
- **Amended statements**: `Papers.arxiv_2202_05800.armijoCond_fedLSGlobalApprox_of_le_half` proves that all $\eta \in (0, 1/2]$ satisfy Armijo; `Papers.arxiv_2202_05800.div_two_lt_armijoBacktrackingStep_fedLSGlobalApprox` proves the universal backtracking bound $\bar{\eta}_t > \beta / 2$ for all $\beta \in (0, 1)$; and `Papers.arxiv_2202_05800.half_le_armijoBacktrackingStep_fedLSGlobalApprox_of_pow` proves $\bar{\eta}_t \ge 1/2$ whenever $\beta^m = 1/2$. *(Note: in the parenthetical example of Remark 6 at `JMLR/section_4.tex`, line 60, realizing $\mathbf{p}_t = \mathbf{e}_{q+1}$ under $\hat{\mathbf{H}}_t = \mathrm{diag}(\lambda_1,\dots,\lambda_q,\rho^*,\dots,\rho^*)$ corresponds to $\mathbf{g}_t = \rho^* \mathbf{e}_{q+1}$, for which both the step-1 decrease $\lambda_n / 2$ and the threshold $\alpha \le \lambda_n / (\lambda_{q+1} + \lambda_n)$ hold as stated; see `remark6_quadCost_eigenmode`.)*

---

### 4. Averaged Local Smoothness Constant $\bar{K}$ vs. Minimal Global Smoothness Constant $K$

- **Source location (`arXiv:2202.05800v2`)**: `JMLR/section_5.tex`, line 60, and `JMLR/Appendix_A.tex`, lines 3–16, Lemma 11.
- **Note**: `JMLR/section_5.tex`, line 60 writes $\hat{\mathbf{H}}_t \le K \mathbf{I}$ where $K$ is the smoothness constant of the global objective $f = \frac{1}{M}\sum_{i=1}^M f^{(i)}$, and Lemma 11 states the damped-phase cost decrease $\gamma_t = \alpha \beta (\bar{\rho}_t / K^2) \omega^2$ in terms of $K$. Under heterogeneous local Hessians, local dominant eigenvalues do not cancel in $\hat{\mathbf{H}}_t$ even when local Hessians average to an isotropic global Hessian with strictly smaller minimal smoothness constant $K < \bar{K} = \frac{1}{M}\sum_{i=1}^M K_i$, so both $\hat{\mathbf{H}}_t \le K \mathbf{I}$ and the decrease formula at $K$ can fail. (Additionally, in `JMLR/Appendix_A.tex`, line 16, negating $\|\mathbf{g}_t\| \to 0$ yields an infinite subsequence with $\|\mathbf{g}_{t_m}\| \ge \epsilon$ rather than $\|\mathbf{g}_t\| > \epsilon$ for all $t$; combining this subsequence with step-wise cost monotonicity $f(\boldsymbol{\theta}^{t+1}) \le f(\boldsymbol{\theta}^t)$ completes the global convergence argument.)
- **Lean counterexample**: `Papers.arxiv_2202_05800.shed_smoothness_counterexample` ($M = 2, n = 2$, $f^{(0)}(\theta) = 5\theta_0^2 + \theta_1^2$, $f^{(1)}(\theta) = \theta_0^2 + 5\theta_1^2$, so $f(\theta) = 3\|\theta\|_2^2$ has minimal global smoothness constant $K = 6$ while $\hat{\mathbf{H}}_0 = 10\mathbf{I} \not\le 6\mathbf{I}$ and the step-0 decrease is strictly smaller than $\alpha \beta (\bar{\rho}_0 / 6^2)\omega^2$) in `Papers/arxiv_2202_05800/GlobalConvergence.lean`.
- **Amended statements**: `Papers.arxiv_2202_05800.shedHessianApprox_le_avgSmooth`, `Papers.arxiv_2202_05800.shed_sufficient_decrease` (using $\bar{K} = \text{avgSmooth } K$), `Papers.arxiv_2202_05800.shed_sufficient_decrease_of_smoothBound` (for any `K_glob` upper-bounding both $\nabla^2 f$ and $\hat{\mathbf{H}}_t$), and `Papers.arxiv_2202_05800.shed_tendsto_minimizer` (Theorem 8).

---

### 5. Averaged Strong-Convexity Constant $\bar{\kappa}$ in Unit Step-Size Lemma

- **Source location (`arXiv:2202.05800v2`)**: `JMLR/Appendix_A.tex`, lines 20–28, Lemma 12 (unit step-size condition).
- **Note**: Line 21 writes $\bar{\kappa} = \sum_{i=1}^M \kappa_i$, omitting the $1/M$ factor present in the paper's definition $\bar{\kappa} = \frac{1}{M}\sum_{i=1}^M \kappa_i$ in Theorem 10 (`JMLR/section_5.tex`, line 117). Because the proof at `JMLR/Appendix_A.tex`, line 100 uses $\hat{\mathbf{H}}_t \ge \bar{\kappa}\mathbf{I}$ and the right-hand side of the unit step-size condition scales quadratically in $\bar{\kappa}$, substituting the unaveraged sum $\sum_{i=1}^M \kappa_i$ does not guarantee unit step acceptance $\eta_t = 1$ for $M \ge 2$.
- **Lean counterexample**: `Papers.arxiv_2202_05800.shedStepSize_sumKappa_counterexample` ($M = 30, n = 1$, $f^{(i)}(\theta) = \theta_0^2 - \cos(\theta_0) + 1$ with $\kappa_i = 1, K_i = 3, L_i = 1$, $\theta_0 = \pi$, $\alpha = 1/4, \beta = 1/2$, satisfying the unaveraged condition with $\sum_{i=1}^{30} \kappa_i = 30$ while $\eta = 1$ gives $f(\theta_0 - p_0) = f(-\pi) = f(\theta_0)$ and `shedStepSize < 1`) in `Papers/arxiv_2202_05800/StepSizeConvex.lean`.
- **Amended statements**: `Papers.arxiv_2202_05800.shedStepSize_eq_one_of_cond` (cleared-denominator form valid for all $\bar{L} \ge 0$) and `Papers.arxiv_2202_05800.shedStepSize_eq_one_of_div_cond` (division form for $\bar{L} > 0$) using `avgKappa κ`.

---

### 6. Optimum-Level vs. Iterate-Level Non-Degeneracy in Theorem 10, Part 2

- **Source location (`arXiv:2202.05800v2`)**: `JMLR/section_5.tex`, lines 130–138 (Theorem 10, Part 2) and `JMLR/Appendix_A.tex`, lines 60 and 70–74.
- **Note**: Part 2 states the non-degeneracy hypothesis as $|\mathcal{X}_t| = 0$ on the iterate set $\mathcal{X}_t = \{k \le t : \bar{\rho}_k = \bar{\lambda}_{n,k}\}$, while step `(2)` of the proof (`JMLR/Appendix_A.tex`, lines 72–74) factors out $1 - \bar{\lambda}_n^o / \bar{\rho}_k^o$ evaluated at the optimum $\boldsymbol{\theta}^*$. When $\nabla^2 f(\boldsymbol{\theta}^*)$ has a repeated trailing eigenvalue that splits at nonzero iterates, one can have $\bar{\rho}_k > \bar{\lambda}_{n,k}$ for all $k$ ($|\mathcal{X}_t| = 0$ for all $t$) while $\bar{\rho}_{k_0}^o = \bar{\lambda}_n^o$ at a single iteration $k_0$ makes the Part 2 upper bound identically $0$ even though the trajectory converges only linearly at a strictly positive rate.
- **Lean counterexample**: `Papers.arxiv_2202_05800.shed_part2_iterate_vs_optimum_counterexample` ($M = 1, n = 3$, $f^{(0)}(\theta) = 5\theta_0^2 + (\frac{5}{4}\theta_1^2 + \frac{1}{2}\cos(\theta_1) - \frac{1}{2}) + \theta_2^2$, full renewals $\mathcal{I} = \mathbb{N}$, $q_1 = 1$ and $q_k = 0$ for $k \ne 1$, satisfying $|\mathcal{X}_t| = 0$ and $\eta_t = 1$ for all $t$, where the Part 2 right-hand side equals $0$ while the root-convergence factor is at least $4/5$) in `Papers/arxiv_2202_05800/ConvexRates.lean`.
- **Amended statements**: `Papers.arxiv_2202_05800.shed_rootConvergenceFactor_le_optLyapunovBound` proves the Part 2 asymptotic Lyapunov bound under the optimum-level condition `∀ t, (shedOptExactMatchSet hf I d t).card = 0` (equivalently `∀ k, shedOptMinEigBar hf < shedOptRhoBar hf I d k`), leveraging finiteness of the spectrum at $\boldsymbol{\theta}^*$ to obtain a uniform positive spectral gap automatically.

---

### 7. Periodic, `Fib-SHED`, and `GN-SHED` Renewal Schedules

- **Source location (`arXiv:2202.05800v2`)**: `JMLR/section_4.tex`, lines 65–70 and 94 (Algorithm 3 & Lemma 7) and `JMLR/section_5.tex`, lines 149–158 (Section 5.1).
- **Note**:
  - **Periodic schedule (`periodicRenewalSet T`)**: `JMLR/section_4.tex:68` writes $\mathcal{I} = \{1, T, 2T, \dots\}$ in 1-indexed notation while the proof of Lemma 7 (`JMLR/section_4.tex:94`) requires exact period-$T$ cycling $c_{k+T} = c_k$. In 0-indexed $\mathbb{N}$, `periodicRenewalSet T = {t : ℕ | t % T = 0}` places renewals at $0, T, 2T, \dots$ so that every block has exact length $T$ (`shedEEPCount_periodicRenewalSet_periodic`).
  - **`Fib-SHED` (`fibRenewalSeq n`, `fibRenewalSet n`)**: `fibRenewalSeq n` implements the literal threshold rule of `JMLR/section_5.tex:151`: $C_0 = 0$, $C_{j+1} = C_j + F_{j+1}$ while $C_j < n - 1$, and $C_{j+1} = C_j + (n - 1)$ once $C_j \ge n - 1$ (`fibRenewalSeq_eq_sum_fib_of_lt`, `fibRenewalSeq_succ_of_le`). For all $n \ge 2$, every step gap satisfies $1 \le C_{j+1} - C_j \le n - 1$ (`fibRenewalGap_pos`, `fibRenewalGap_le`), yielding bounded delay $n - 2$ (`hasBoundedRenewalDelay_fibRenewalSet_sub_two`) and superlinear convergence (`shed_superlinear_of_fibRenewalSet`, `logistic_fibSHED_superlinear`). At the degenerate dimension $n = 1$, $n - 1 = 0$ keeps $C_j = 0$ constant, so the superlinear theorems require `2 ≤ n`.
  - **`GN-SHED` (`gnRenewalSet` and coupled `gnShedTrajectory` / `gnShedRenewalSet`)**: In addition to the standalone schedule `gnRenewalSet gnorm b n` (proving bounded delay $\le n$ for any gradient-norm sequence `gnorm : ℕ → ℝ`, `hasBoundedRenewalDelay_gnRenewalSet`), the formalization defines the coupled state-machine trajectory `gnShedTrajectory hf d α β b θ₀` with induced gradient-norm sequence `gnShedGradNorm` and renewal set `gnShedRenewalSet`, proving trajectory equivalence `gnShedTrajectory_eq_shedTrajectory`, bounded delay `hasBoundedRenewalDelay_gnShedRenewalSet`, global convergence (`gnShed_tendsto_minimizer`), and R-linear convergence (`gnShed_eventually_linear`).

## Source & Attribution

- **Title**: *SHED: A Newton-type algorithm for federated learning based on incremental Hessian eigenvector sharing*
- **Author(s)**: Nicolò Dal Fabbro, Subhrakanti Dey, Michele Rossi, Luca Schenato
- **Copyright**: Copyright © 2022 Nicolò Dal Fabbro, Subhrakanti Dey, Michele Rossi, Luca Schenato (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.05800 (`arXiv:2202.05800v2`); arXiv cs.LG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: Every mathematical definition, optimization model, algorithm recurrence, assumption, lemma, theorem, corollary, and analytical remark in Sections 2–5 and Appendix A of `arXiv:2202.05800v2` (`newMain_2.tex`), including concrete instantiations on regularized empirical least squares, federated `ℓ²`-regularized binary logistic regression, periodic renewals, and the `Fib-SHED` and `GN-SHED` renewal schedules.
- **Omitted empirical material**: Empirical dataset benchmarks and simulation plots in Section 6 (Million Song, Online News Popularity, FMNIST, Rayleigh channel simulation experiments) and Appendix B (EMNIST digits and `w8a` plots) are empirical evaluations outside formalization scope.
- **Statement discrepancies**: Six boundary and normalization discrepancies identified in `arXiv:2202.05800v2` are documented with intended-domain Lean counterexamples and amended theorems—along with schedule indexing and coupling conventions—in `## Formalization Notes`.

## Mathematical Carriers

All declarations live inside `namespace Papers.arxiv_2202_05800` and are stated directly on shared `Mathlib`, `TauCeti`, and `PaperLib` carriers:

- Parameter and gradient space: `EuclideanSpace ℝ (Fin n)` with standard inner product `⟪·, ·⟫_ℝ` and Euclidean norm `‖·‖`.
- Hessians and spectral decompositions: `Matrix (Fin n) (Fin n) ℝ`, `Matrix.PosDef`, `Matrix.IsHermitian.eigenvalues₀` (sorted in nonincreasing order), Loewner order (`MatrixOrder`), and `ℓ²` operator norm (`Matrix.Norms.L2Operator`).
- Differential calculus and line search: `ContDiff ℝ 2`, `gradient`, `Optimization.hessianMat`, `Optimization.averageHessianMat`, and `Optimization.SatisfiesArmijo`.
- Asymptotic convergence rates: `Optimization.rootConvergenceFactor`, `Optimization.ConvergesRLinearlyTo`, and `Optimization.ConvergesRSuperlinearlyTo`.

## Section-to-Module Mapping

| Paper section (`arXiv:2202.05800v2`) | Lean module | Principal declarations |
|:--- |:--- |:--- |
| Section 2 (spectral Hessian approximation and Newton-type update) | `Papers/arxiv_2202_05800/SpectralApprox.lean` | `spectralTruncApprox`, `spectralTruncApprox_eq_sum_outer`, `spectralTruncApprox_eq_sum_scaled`, `fedAvgMatrix`, `ntUpdate`, `witnessMat2D` |
| Sections 3–5 (discrete-time error system and Lyapunov exponent bounds) | `Papers/arxiv_2202_05800/DiscreteLyapunov.lean` | `matPrefixProd`, `matrixProductLyapunovExp`, `matrixRightProductLyapunovExp_eq_of_symm_posDef`, `scalarProductLyapunovBound`, `scalarProductLyapunovBound_periodic`, `scalarProductLyapunovBound_le_of_eventually_le_add`, `scalarProductLyapunovBound_eq_zero_of_superlinear_set` |
| Section 2 & Section 3.1 (Theorem 1, Corollary 2) | `Papers/arxiv_2202_05800/LeastSquares.lean` | `quadCost`, `lsAgentCost`, `lsAgentHessian`, `lsRhoStar`, `lsOptimalStep`, `lsRate`, `lsBestRate`, `lsOptParamSet`, `lsBestRate_le_lsRate`, `lsRate_eq_lsBestRate_iff`, `norm_ntUpdate_quadCost_lsRhoStar_le` |
| Section 3.2 (Algorithm 1, Theorem 3) | `Papers/arxiv_2202_05800/FederatedLS.lean` | `fedLSLocalApprox`, `fedLSGlobalApprox`, `fedLSContraction`, `shedLSEEPCount`, `shedLSTrajectory`, `norm_ntUpdate_quadCost_fedLS_le`, `norm_shedLSTrajectory_sub_le`, `shedLSContraction_antitone`, `shedLSTrajectory_eq_of_ge`, `norm_ntUpdate_quadCost_fedWeightedLS_le`, `witnessFedPair` |
| Section 2 (local Lipschitz-Hessian assumption) & Section 4.1 (Armijo backtracking line search) | `Papers/arxiv_2202_05800/ConvexDefs.lean` | `armijoCond`, `satisfiesArmijo_iff_armijoCond`, `armijoBacktrackingStep`, `IsLocalSmoothStronglyConvex`, `minimizerOfStrongConvex`, `fedCost`, `IsFedSmoothStronglyConvex`, `avgKappa`, `avgSmooth`, `avgLip` |
| Section 2 (Logistic Regression) | `Papers/arxiv_2202_05800/LogisticRegression.lean` | `logisticLoss`, `logisticAgentCost`, `gradient_logisticAgentCost`, `isLocalSmoothStronglyConvex_logisticAgentCost`, `isFedSmoothStronglyConvex_logisticAgentCost` |
| Section 4.1–4.2 (Lemma 4, Corollary 5, Remark 6, periodic SHED-LS variant, Lemma 7) | `Papers/arxiv_2202_05800/LineSearchPeriodic.lean` | `lsArmijoStepCandidate`, `armijoCond_lsArmijoStepCandidate`, `div_two_lt_armijoBacktrackingStep_fedLSGlobalApprox`, `armijoBacktrackingStep_cvxGlobalApprox_eq_one`, `remark6_quadCost_eigenmode`, `periodicRenewalSet`, `shedLSPeriodicTrajectory`, `shedLSPeriodicCycleBound`, `scalarProductLyapunovBound_shedLSPeriodic_const_one`, `rootConvergenceFactor_shedLSPeriodic_const_one_le`, `shedLSPeriodicCycleBound_succ_le`, `shedLSPeriodicCycleBound_dim_eq_zero` |
| Section 5 & Appendix A (Algorithm 2, Lemma 11, Theorem 8) | `Papers/arxiv_2202_05800/GlobalConvergence.lean` | `lastRenewal`, `shedEEPCount`, `cvxTailRho`, `cvxLocalApprox`, `cvxGlobalApprox`, `shedTrajectory`, `shed_sufficient_decrease`, `shed_gradient_tendsto_zero`, `shed_tendsto_minimizer` |
| Section 5 & Appendix A (bounded renewal-delay assumption, Theorem 9, Lemma 12, Section 5.1) | `Papers/arxiv_2202_05800/StepSizeConvex.lean` | `HasBoundedRenewalDelay`, `fibRenewalSet`, `gnRenewalSet`, `gnShedState`, `gnShedTrajectory`, `gnShedRenewalSet`, `gnShedTrajectory_eq_shedTrajectory`, `hasBoundedRenewalDelay_gnShedRenewalSet`, `gnShed_tendsto_minimizer`, `shedLinearCoeff`, `shedQuadCoeff`, `norm_shedTrajectory_succ_sub_minimizer_le`, `shedDelayMaxError`, `shedStepSize_eq_one_of_cond`, `shedStepSize_eq_one_of_div_cond` |
| Section 5 & Appendix A (Theorem 10 Parts 1–3, convex Lyapunov bound, `Fib-SHED`, `GN-SHED`) | `Papers/arxiv_2202_05800/ConvexRates.lean` | `shedUnitStepRate`, `shed_invariance_of_entry`, `shed_linear_convergence_of_entry`, `shed_eventually_linear_of_boundedDelay`, `shed_rootConvergenceFactor_le_optLyapunovBound`, `shed_rootConvergenceFactor_periodic_le`, `shed_superlinear_convergence_of_card_exactMatch`, `shed_superlinear_of_periodic_ge_dim`, `shed_superlinear_of_fibRenewalSet`, `logistic_fibSHED_superlinear`, `gnShed_eventually_linear` |

## Verification

Build and verify the formalization from the repository root with:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2202_05800
lake exe axioms --module Papers.arxiv_2202_05800
```
