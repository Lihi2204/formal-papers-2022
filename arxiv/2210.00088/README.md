# Statistical Learning for $\psi$-Weakly Dependent Processes (`arXiv:2210.00088`)

Lean 4 formalization of Mamadou Lamine Diop and William Kengne, *Statistical learning for $\psi$-weakly dependent processes* (`arXiv:2210.00088`), corresponding to `Stat_learn_weak_dep_v28_bis.tex` (English). Under standard Lean axioms, this formalization proves all sound definitions, ERM consistency (`erm_consistency_of_finite_covering`), `bound_var_fast`, and Section 4.1–4.2 results (including `ProbabilityTheory.condDistrib`-based `tauCoeff` finiteness, `tau_ge_theta_of_bdd_one` / `tau_ge_theta_of_monotone_sq`, and `theta_weak_dep_lag_window_process` with the Dedecker-2007 `‖g₁‖_∞ ≤ 1` guard), while formally refuting key concentration and generalization claims in Sections 2–3 (`L297`, `\label{prop2}`(i)–(ii)), establishing necessity counterexamples for the unguarded literal `L731` $\theta \le \tau$ comparison (`tau_ge_theta_without_bdd_one_false`, `tau_ge_theta_monotone_false`), omitting strictly dependent downstream bounds, and giving a counterexample to and sharply repairing two local claims (`\label{exampl_loss}` squared-loss Lipschitz constant and `L834` lag-window weak-dependence coefficients) — see **Refuted Key Results** and [Formalization Notes](#formalization-notes).

## Formalization Scope

This formalization is verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axiomatized megatheorems, with all declarations confined inside `namespace Papers.arxiv_2210_00088`.

- **Sound definitions and results**: Formalizes all Section 1–4 definitions (two-sided $\psi$-weak dependence, stationarity and ergodicity via `ProbabilityTheory.intShift`, `(A1)`–`(A4)`, Hölder spaces $\mathcal{C}^s(\overline{\mathcal{X}})$, affine causal models with exogenous covariates $\mathcal{AC}$-$X(\mathcal{M}, f)$, $\tau$-dependence coefficients via the regular conditional distribution kernel `ProbabilityTheory.condDistrib`, and linear autoregressive predictors), covering-number and loss bounds (`coveringNumber_eq_paperInf`, `lossSupLip_le`, `exampl_loss_abs_satA2`, `lipschitz_loss_comp`), weak-dependence comparisons (`isPsiWeaklyDependent_{eta_of_theta,lambda_of_eta,lambda_of_kappa}`), ERM consistency under finite covering numbers (`erm_consistency_of_finite_covering`), the uniform $\mathcal{O}(n)$ partial-sum variance bound (`bound_var_fast`), and all Section 4.1–4.2 results (`tauPairCoeff_le_two_integral`, `tauCoeff_ne_top_of_uniform_L1`, `tauCoeff_ne_top_of_stationary`, `tau_ge_theta_of_bdd_one_of_uniform_L1`, `tau_ge_theta_of_bdd_one`, `tau_ge_theta_of_monotone_sq`, `bounded_causal_expansion_of_bounded_innovations`, `bounded_causal_expansion_sat_A1_A2`, `acx_geometric_rate_bound` with exact $\sqrt{\log(\alpha)\log(a)}$ exponent, `cond_under_WD_mu_two_of_exp_sqrt`, `acx_riemannian_rate_bound`, `riemannian_o_j_neg_two`, `linearARPredictor_satisfies_A4`, `linearARPredictor_isHolderCsOn`, `linearARPredictor_isCompact_of_isCompact`, `linearARPredictor_param_isCompact`, `lip_predict_satisfies_A1_of_isBounded`, `lip_predict_satisfies_A1_of_bounded_sup`, repaired `theta_weak_dep_lag_window_process`, and decay-rate preservation).
- **Joint standing-hypothesis non-vacuity**: `Papers.arxiv_2210_00088.exists_joint_standing_assumptions_witness` constructs an explicit nontrivial probability process and hypothesis space jointly satisfying `(A1)`–`(A4)`, `IsTargetHypothesis`, `IsEmpiricalTarget`, `lossSupLip = 1`, `lossSupBound = 1`, and finite covering numbers.
- **Refuted key claims and repairs**: Several literal claims in Sections 2–4 fail under the paper's stated hypotheses (see `## Formalization Notes` and **Refuted Key Results** below): the squared-loss Lipschitz constant in `\label{exampl_loss}` is refuted and amended (`4 * B_Y`), the literal *"same coefficients $\theta(j)$"* claim in Section 4.2 (`L834`) is refuted and repaired via lag-shifted coefficients `(p + 1) * θV (r - p)` (`theta_weak_dep_lag_window_process`), the literal `L731` $\theta \le \tau$ comparison without the Dedecker-2007 `‖g₁‖_∞ ≤ 1` guard or `StrictMono t` index condition is refuted (`tau_ge_theta_without_bdd_one_false`, `tau_ge_theta_monotone_false`) alongside the proved quadratic relaxation `tau_ge_theta_of_monotone_sq`, and `L297` covering finiteness without pre-compactness of $\mathcal{X}$ together with `\label{rmk1}`, and `\label{prop2}`(i)–(ii) are formally refuted under standard Lean axioms. Strictly dependent downstream results `\label{prop_fast}`, and `\label{prob_R_R_n_abs}` are omitted.
- **Empirical simulations**: Section 4.3 (`Stat_learn_weak_dep_v28_bis.tex:857–918`, Figure `\label{Graphe_Sim}`, `Graphe_Simulation.pdf`) presents empirical Monte Carlo simulation plots for ARX(2) and TARX(1) models rather than formal mathematical theorems.

## Formalization Notes

Source: Mamadou Lamine Diop and William Kengne, *Statistical learning for $\psi$-weakly dependent processes*, `arXiv:2210.00088` (`Stat_learn_weak_dep_v28_bis.tex`, CC BY 4.0).

All counterexamples and disproofs below are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on genuine canonical carriers satisfying **all** Section 1–4 standing and local assumptions, alongside the public standing-hypothesis non-vacuity theorem `Papers.arxiv_2210_00088.exists_joint_standing_assumptions_witness`.

---

### 1. Covering-number finiteness under `(A1)` without pre-compactness (`L297`)

- **Source location**: Section 2, `Stat_learn_weak_dep_v28_bis.tex:297`.
- **Claimed statement**: *"Under the pre-compact condition in (**A1**), for any $\epsilon > 0$, the $\epsilon$-covering number $\mathcal{N}(\mathcal{H}, \epsilon)$ is finite."*
- **Note**: Assumption `(A1)` (`L281–282`) only requires $\mathcal{H} \subset \Lambda_{1,\mathcal{K}_{\mathcal{H}}}(\mathcal{X},\mathcal{Y})$ and $\sup_{h \in \mathcal{H}} \|h\|_\infty < \infty$; it does not require pre-compactness (or boundedness) of $\mathcal{X}$. On an unbounded domain $\mathcal{X} = \mathbb{R}$, a countable family of shifted $1$-Lipschitz tent functions taking values in $[0,1]$ satisfies `(A1)` (together with `(A2)` and `(A3)`) while having infinite $(1/3)$-covering number (`Metric.coveringNumber (1 / 3) H = ⊤`). Pre-compactness of $\mathcal{X}$ (imposed separately in `(A4)` when $\mathcal{X} \subset \mathbb{R}^d$) is required.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2210_00088.L297_covering_not_finite_of_A1` (`RefutationsCore.lean`).

### 2. Squared-loss Lipschitz constant (`\label{exampl_loss}`, `L301–305`)

- **Source location**: Section 2, `Stat_learn_weak_dep_v28_bis.tex:301–305`.
- **Claimed statement**: When $\mathcal{Y}$ is bounded, $\ell(y, y') = \|y - y'\|_{\mathcal{Y}}^2$ satisfies `(A2)` with $\mathcal{K}_\ell = 2 \sup_{y \in \mathcal{Y}} \|y\|_{\mathcal{Y}}$.
- **Note**: In
  $$|\|y_1 - y_2\|_{\mathcal{Y}}^2 - \|y'_1 - y'_2\|_{\mathcal{Y}}^2| = \big|\|y_1 - y_2\|_{\mathcal{Y}} - \|y'_1 - y'_2\|_{\mathcal{Y}}\big| \cdot (\|y_1 - y_2\|_{\mathcal{Y}} + \|y'_1 - y'_2\|_{\mathcal{Y}}),$$
  each difference norm can be up to $2 \sup_{y \in \mathcal{Y}} \|y\|_{\mathcal{Y}}$, so their sum is bounded sharply by $4 B_Y$ rather than $2 B_Y$ (for instance on $\mathcal{Y} = [-1, 1]$ with $(y_1, y_2) = (1, -1)$ and $(y'_1, y'_2) = (0, -1)$, $|4 - 1| = 3 > 2 \cdot (1 + 0) = 2$).
- **Lean 4 counterexample and formalization**:
  - Disproof of the literal `2 * sSup (norm '' 𝒴)` bound: `Papers.arxiv_2210_00088.exampl_loss_sq_claimed_Kl_false` (`RefutationsCore.lean`).
  - Adjusted formulation with $\mathcal{K}_\ell = 4 B_Y$ and $M = 4 B_Y^2$ (for $0 < B_Y$): `Papers.arxiv_2210_00088.exampl_loss_sq_satA2_repaired` (`LearningRiskBounds.lean`).

### 3. Partial-sum variance bound omitting Lipschitz constants (`\label{rmk1}`, `L412–418`)

- **Source location**: Section 3.1, `Stat_learn_weak_dep_v28_bis.tex:412–418` (`\label{rmk1}`, citing Remark 2 of Doukhan and Neumann (2007), *Stochastic Processes and their Applications* 117(7), 878–903).
- **Claimed statement**: Under `(A1)`–`(A3)`, for any $h \in \mathcal{H}$,
  $$\mathbb{E}\Big[\Big(\sum_{i=1}^n \big(\ell(h(X_i), Y_i) - \mathbb{E}[\ell(h(X_0), Y_0)]\big)\Big)^2\Big] \le 2 n M^2 \Psi(1, 1) L_1.$$
- **Note**: In `(A3)`, weak dependence of $Z_t = (X_t, Y_t)$ is measured against $\Lambda_1(\mathcal{Z})$ functions ($\mathrm{Lip} \le 1$), whereas the composed loss $(x, y) \mapsto \ell(h(x), y)$ has Lipschitz constant $\mathcal{K}_\ell(\mathcal{K}_{\mathcal{H}} + 1)$ (`L937`), not $1$ or $M$. Rescaling into $\Lambda_1(\mathcal{Z})$ introduces a factor $(\mathcal{K}_\ell(\mathcal{K}_{\mathcal{H}} + 1))^2$ into off-diagonal covariances (as handled in the proved bound `bound_var_fast`). On a two-point clipped-ramp hypothesis space over an $n$-step dyadic Bernoulli window process (`n = 10`, `p = 1/100`, `δ = 1/100`, where $M = 1$, $\Psi(1,1) = 1$, $L_1 = 4 \delta^2$, and $\mathcal{K}_{\mathcal{H}} = 100 \cdot 2^{10}$), the partial-sum variance exceeds $4/5 > 2 n M^2 \Psi(1,1) L_1 = 2 \cdot 10 \cdot 1 \cdot 1 \cdot 4 \cdot 10^{-4}$.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2210_00088.rmk1_variance_bound_false` (`RefutationsCore.lean`).

### 4. Exponential and uniform concentration inequalities (`\label{prop1}`, `L372–429`)

- **Source location**: Section 3.1, `Stat_learn_weak_dep_v28_bis.tex:372–387`, `L395–406` (`\label{th1}` / `\label{prob_R_R_n}`), and `L420–429` (`\label{rem_R_hat_R}` in `\label{rmk1}`), together with the strictly dependent symmetric and two-sided forms `\label{prob_R_n_R}` (`L435–439`) and `\label{prob_R_R_n_abs}` (`L443–447`).
- **Claimed statements**:
  - Proposition 1 (`L372–387`) bounds $P\{R(h) - \widehat{R}_n(h) > \varepsilon\}$ using $B_n = 2 M L_2 \max(2^{4+\mu} n M^2 L_1 / A_n, 1)$ without dependence on $\mathcal{K}_{\mathcal{H}}, \mathcal{K}_\ell$ or the normalization $\Psi$.
  - Theorem 1 (`L395–406`) deduces the covering-number uniform bound using the same $(A_n, B_n)$.
  - Remark 1 (`L420–429`) further substitutes $A_n = 2 n M^2 \Psi(1, 1) L_1$ (the refuted bound of item 3) and halves the denominator factors (`C_1 n + 2 C_2^{1/(\mu+2)} (n\varepsilon/2)^{(2\mu+3)/(\mu+2)}` with $n^2 \varepsilon^2 / 4$).
- **Note**: Applying Theorem 1 and Proposition 8 of Doukhan and Neumann (2007) to the unnormalized bounded observable $\ell(h(X_i), Y_i)$ requires scaling $k$-fold covariance constants by $\mathcal{K}_\ell(\mathcal{K}_{\mathcal{H}} + 1)$ (and incorporating $\Psi$). Because $B_n$ in `prop1` and `th1` (and $C_1, C_2$ in `rem_R_hat_R`) omits $\mathcal{K}_{\mathcal{H}}$ and $\mathcal{K}_\ell$, choosing steep clipped-ramp predictors (`\mathcal{K}_{\mathcal{H}} = 2^n` with $n = m^3$, $m = 2^{15}$ or $2^{17}$, and Bernoulli parameter $p = (10 n^2)^{-1}$) yields $A_n = \frac{3}{10} n$, keeps the exponential RHS far smaller than $p$, and violates all three inequalities on the single-coordinate event $\{\omega_1 = \mathrm{true}\}$ of probability $p$. Strictly dependent downstream equations `\label{prob_R_n_R}` (`L435–439`, symmetric `th1` bound) and `\label{prob_R_R_n_abs}` (`L443–447`, two-sided `rem_R_hat_R` bound) are omitted accordingly.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2210_00088.prop1_false`, `Papers.arxiv_2210_00088.th1_false`, and `Papers.arxiv_2210_00088.rem_R_hat_R_false` (`RefutationsCore.lean`).

### 5. Asymptotic concentration inequality (`\label{th2}` / `\label{prob_R_R_n_asymp}`, `L468–480`)

- **Source location**: Section 3.1, `Stat_learn_weak_dep_v28_bis.tex:468–480` (`\label{th2}`, invoking Theorem 2 of Hwang and Shin (2014), *Communications for Statistical Applications and Methods* 21(3), 245–251).
- **Claimed statement**: Under `(A1)`–`(A2)` and $\epsilon_j = \mathcal{O}(j^{-2})$, for every $\nu \in (0, 1]$ and sufficiently large $n$,
  $$P\Big\{\sup_{h \in \mathcal{H}} [R(h) - \widehat{R}_n(h)] > \varepsilon\Big\} \le C_3 \, \mathcal{N}\Big(\mathcal{H}, \frac{\varepsilon}{4L}\Big) \exp\Big(\log \log n - \frac{n^2 \varepsilon^2 / 4}{A'_n + B'_n (n\varepsilon/2)^\nu}\Big)$$
  with $A'_n \ge \mathrm{Var}(\sum_{i=1}^n \ell(h(X_i), Y_i))$, $B'_n = \frac{n^{3/4}\log n}{A'_n}$, and some constant $C_3 > 0$.
- **Note**: Even on a fixed i.i.d. Bernoulli process (where $\epsilon_j = 0$ for all $j \ge 1$, `(A1)`–`(A4)` hold, and $A'_n = n / 1000$ bounds the variance uniformly over $h \in \mathcal{H}$), dividing by $A'_n$ in $B'_n = \frac{n^{3/4} \log n}{A'_n}$ makes $B'_n (n\varepsilon/2)^\nu = O(n^{\nu - 1/4}\log n) = o(n)$ at $\varepsilon = 1/2$ for every $\nu \in (0, 1]$. Thus the exponential denominator is $O(n)$ and the RHS is bounded above by $2 C_3 (\log n) \exp(-31 n) < p^n$ for all sufficiently large $n$, whereas $\{\omega : \exists h \in \mathcal{H},\, 1/2 < R(h) - \widehat{R}_n(h)(\omega)\}$ contains the cylinder $\{\omega_1 = \dots = \omega_n = \mathrm{true}\}$ of probability $p^n = 1000^{-n}$.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2210_00088.th2_false` (`RefutationsCore.lean`).

### 6. Generalization bounds in Proposition 2 (`\label{prop2}`, `L519–552`)

- **Source location**: Section 3.2, `Stat_learn_weak_dep_v28_bis.tex:519–552`.
- **Claimed statements**: Assuming `(A1)`–`(A4)`, the covering-number bound `\label{eq_cov_nb}` (`L1062`), and the sample-size condition `\label{prop_cond_n}` (`L525`), with unique positive root $\varepsilon_1(n, \eta)$ of `\label{eq2_proof_prop2}` (`L1089`) and $\varepsilon'_1(n, \eta) = [\log(1/\eta)/C_{n,1}]^{\mu+2}$:
  - (i) $P\{R(\widehat{h}_n) - \widehat{R}_n(\widehat{h}_n) \le \varepsilon_1(n, \eta)\} \ge 1 - \eta$;
  - (ii) $P\{R(\widehat{h}_n) - R(h_{\mathcal{H}}) \le \varepsilon_1(n, \eta) + \varepsilon'_1(n, \eta)\} \ge 1 - 2\eta$.
- **Note**: Part (i) invokes the refuted bound `\label{rem_R_hat_R}` (`L1067–1122`), inheriting $C_1, C_2$ without $\mathcal{K}_{\mathcal{H}}, \mathcal{K}_\ell$; part (ii) additionally invokes `prop1` and uses $\varepsilon'_1(n,\eta) = [\log(1/\eta)/C_{n,1}]^{\mu+2}$ (`L549`, contrasting also with `L1160`). On `dyadicWindowProcessEuc n (1/8) 1` with `n = 2^99`, `p = (10 n)^{-1}`, `η = (100 n)^{-1}`, `s = 1/2`, `d = 1`, `C₀ = 1`, all assumptions `(A1)`–`(A4)`, and `\label{prop_cond_n}` hold, `\label{eq2_proof_prop2}` has unique positive root $\varepsilon_1 < 1/4$, and $\varepsilon'_1 < 1/100$; yet on $\{\omega_1 = \mathrm{true}\}$ (probability $p > 2\eta > \eta$), every empirical risk minimizer satisfies $R(\widehat{h}_n) - \widehat{R}_n(\widehat{h}_n) \ge 9/10 > \varepsilon_1$ and $R(\widehat{h}_n) - R(h_{\mathcal{H}}) \ge 9/10 - 1/2 = 2/5 > \varepsilon_1 + \varepsilon'_1$.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2210_00088.prop2_part_i_false` and `Papers.arxiv_2210_00088.prop2_part_ii_false` (`RefutationsProp2.lean`).

### 7. Strictly dependent downstream result omitted (`\label{prop_fast}`, `L560–591`)

- **Source location**: Section 3.2, `Stat_learn_weak_dep_v28_bis.tex:560–591`.
- **Dependency**: Proposition 3 directly substitutes $(C_3, \nu)$ and `\label{prob_R_R_n_asymp}` (`\label{appl_DN07_fast_1}`, `L1028`, `L1186–1270`) from the refuted Theorem 2, defining $C_{n,2}$ and $C'_{n,2}$ via $B'_n = (\log n)/(n^{1/4} C)$. Rather than proving a conditional wrapper under a false premise, this strictly dependent Case-2 downstream result is listed under **Refuted Key Results** below.

### 8. Lag-window $\theta$-weak dependence coefficients (`L834`)

- **Source location**: Section 4.2 item (iii), `Stat_learn_weak_dep_v28_bis.tex:834`.
- **Claimed statement**: After recalling that $(Y_t, \chi_t)_{t \in \mathbb{Z}}$ is $\theta$-weakly dependent with coefficients $\theta(j)$ under (`\ref{Assum_lip_coefs}`), the text writes: *"One can easily see that, $(X_t, Y_t)_{t \in \mathbb{Z}}$ is also $\theta$-weakly dependent with the same coefficients $\theta(j)$."*
- **Note**: Since $X_t = ((Y_{t-1}, \chi_{t-1}), \dots, (Y_{t-p}, \chi_{t-p}))$ packages the $p$-step past of $V_t = (Y_t, \chi_t)$, separating $(X_{s_i}, Y_{s_i})$ and $(X_{t_j}, Y_{t_j})$ by lag $r$ only separates $V_{s_i}$ from $V_{t_j - p}$ by $r - p$ (with overlap when $1 \le r \le p$) and bundles $p + 1$ copies of $V$ into $Z_t = (X_t, Y_t)$. For every $p \ge 1$, an i.i.d. Rademacher `AC-X` process ($Y_t = \xi_t \in \{-1, 1\}$, $\chi_t = 0$, all contraction coefficients $\alpha_k = 0$, $\theta_V(j) = 0$ for all $j \ge 1$) satisfies all Section 4.2 hypotheses yet satisfies $\mathrm{Cov}(Y_0, X_1^{(1)}) = \mathrm{Var}(Y_0) = 1 > 0 = \theta_V(1)$.
- **Lean 4 counterexample and formalization**:
  - Counterexample refuting the literal same-coefficients claim for all $p \ge 1$: `Papers.arxiv_2210_00088.lag_window_same_theta_coeff_false` (`LagThetaInheritance.lean`).
  - Repaired lag-shifted modulus $\theta_Z(r) = \max(2(p+1)B, (p+1)\theta_V(0))$ for $r < p$ and $\theta_Z(r) = (p+1)\theta_V(r - p)$ for $r \ge p$, together with preservation of both geometric $\mathcal{O}(\exp(-\kappa\sqrt{j}))$ and Riemannian $\mathcal{O}((\log j / j)^{\gamma - 1})$ rates: `Papers.arxiv_2210_00088.theta_weak_dep_lag_window_process`, `Papers.arxiv_2210_00088.theta_weak_dep_lag_preserves_exp_sqrt`, and `Papers.arxiv_2210_00088.theta_weak_dep_lag_preserves_riemannian` (`LagThetaInheritance.lean`).

### 9. Dedecker boundedness (`‖g₁‖_∞ ≤ 1`), index-strictness (`StrictMono t`), and `condDistrib` representation in $\theta \le \tau$ (`L318–337`, `L713–731`, `L834`)

- **Source location**: Section 2 Definition 2.1 (`Stat_learn_weak_dep_v28_bis.tex:268–273`, `L318–337`), Section 4.1 (`L713–731`), and Section 4.2 item (iii) (`L834`).
- **Claimed statements**: Definition 2.1 defines $\Lambda_1(E) = \Lambda_{1,1}(E,\mathbb{R})$ with $\|h\|_\infty < \infty$ (without $\|h\|_\infty \le 1$) and allows non-strictly increasing tuples $s_1 \le \dots \le s_u \le s_u + r \le t_1 \le \dots \le t_v$. Section 4.1 defines $\tau(\mathcal{V}, U)$ via the regular conditional distribution $\mathbb{P}_{U|\mathcal{V}}$ (`L716`) and $\tau(j)$ over strictly increasing future tuples $i + j \le j_1 < \dots < j_\ell$ (`L724`), then asserts $\eta(j) \le \theta(j) \le \tau(j)$ for all $j \ge 0$ (`L731`). Section 4.2 (`L834`) asserts $\theta$-weak dependence of $(X_t, Y_t)$ from that of $(Y_t, \chi_t)$.
- **Note**:
  1. **Dedecker (2007) `‖g₁‖_∞ ≤ 1` guard**: In Dedecker and Prieur (2004) and Dedecker et al. (2007, *Weak Dependence*, Section 2.1), the $\theta$-weak dependence inequality $|\mathrm{Cov}(g_1(Z_s), g_2(Z_t))| \le v \, \mathrm{Lip}(g_2) \, \theta(r)$ requires $\|g_1\|_\infty \le 1$ (`∀ x, |g₁ x| ≤ 1`), because $\psi_{\theta}$ does not depend on $\|g_1\|_\infty$ or $\mathrm{Lip}(g_1)$. Without $\|g_1\|_\infty \le 1$, rescaling or translating a $\Lambda_1$-bounded function violates both `L731` and `L834`: on a stationary ergodic moving-average Bernoulli process `Z_t = 100 ξ_t + ξ_{t-1}`, `tauCoeff Z P 1 ≤ 2` while `g₁(x) = clamp₁₀₁(x₀) ∈ Λ₁(ℝ)` achieves `Cov = 100 > 2` (`tau_ge_theta_without_bdd_one_false`). Accordingly, both `Papers.arxiv_2210_00088.tau_ge_theta_of_bdd_one` (and `_of_uniform_L1` / `_of_monotone_sq`) and `Papers.arxiv_2210_00088.theta_weak_dep_lag_window_process` explicitly require `∀ x, |g₁ x| ≤ 1` (while `IsPsiWeaklyDependent` in `Defs.lean` preserves literal Definition 2.1).
  2. **Index strictness (`StrictMono t` vs `Monotone t`)**: Because $\tau_k(j)$ (`L724`) takes the supremum only over strictly increasing indices $j_1 < \dots < j_\ell$, repeating coordinates in `t : Fin v → ℤ` (`Monotone t`) can multiply the $\ell^1$-Lipschitz constant by $v$ relative to the compressed distinct-coordinate tuple, violating the linear-$v$ bound `v * l1TupleLip g₂ * τ(r)` (on a stationary ergodic Bernoulli pair process with `v = 3`, `t = ![11, 11, 12]`, `‖g₁‖_∞ ≤ 1`, `Cov = 1 > 3 · 1 · (1/4)` in `tau_ge_theta_monotone_false`). Thus `tau_ge_theta_of_bdd_one` assumes `StrictMono t`, while `tau_ge_theta_of_monotone_sq` (`AffineCausalResults.lean`) proves the sharp bound `v^2 * l1TupleLip g₂ * (tauCoeff Z P r).toReal` for arbitrary `Monotone t`.
  3. **Regular conditional distribution and proved finiteness (`tauCoeff ≠ ⊤`)**: `tauPairCoeff` (`Defs.lean`) is formalized using a single regular conditional probability kernel `ProbabilityTheory.condDistrib` given `mV ⊓ mΩ` (`L716`), rather than per-function conditional expectation representatives. Using this kernel, finiteness $\tau(\mathcal{V}, U) \le 2\mathbb{E}[\|U\|_{\ell^1}]$ and `tauCoeff Z P r ≠ ⊤` are proved unconditionally under uniform $L^1$ bounds (`tauPairCoeff_le_two_integral`, `tauCoeff_le_of_uniform_L1`, `tauCoeff_ne_top_of_uniform_L1`) and under strict stationarity plus $L^1$ integrability at time $0$ (`tauCoeff_ne_top_of_stationary`), eliminating any external `tauCoeff ≠ ⊤` assumption from `tau_ge_theta_of_bdd_one` (`L713`, `L719`, `L731`).
- **Lean 4 formalization**:
  - Kernel-based finiteness and $\theta \le \tau$ bounds (`tauPairCoeff_le_two_integral`, `tauCoeff_ne_top_of_uniform_L1`, `tauCoeff_ne_top_of_stationary`, `tau_ge_theta_of_bdd_one_of_uniform_L1`, `tau_ge_theta_of_bdd_one`, `tau_ge_theta_of_monotone_sq`): `AffineCausalResults.lean`.
  - Necessity counterexamples (`tau_ge_theta_without_bdd_one_false`, `tau_ge_theta_monotone_false`): `TauThetaCounterexamples.lean`.
  - Lag-window $\theta$-weak dependence with `‖g₁‖_∞ ≤ 1` (`theta_weak_dep_lag_window_process`): `LagThetaInheritance.lean`.

## Source & Attribution

- **Title**: *Statistical learning for $\psi$-weakly dependent processes*
- **Author(s)**: Mamadou Lamine Diop, William Kengne
- **Copyright**: Copyright © 2022 Mamadou Lamine Diop, William Kengne (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.00088 (`arXiv:2210.00088`); arXiv math.ST
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

Each disproof below is proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) while preserving all standing and local hypotheses of the source claim (details and counterexample parameters in `## Formalization Notes`):

- `L297` (`Stat_learn_weak_dep_v28_bis.tex:297`, `arXiv:2210.00088`): refuted by `Papers.arxiv_2210_00088.L297_covering_not_finite_of_A1`; see `## Formalization Notes`.
- `exampl_loss` (`Stat_learn_weak_dep_v28_bis.tex:301–305`, `arXiv:2210.00088`): claimed squared-loss Lipschitz constant `2 * sup_{y ∈ 𝒴} ‖y‖` refuted by `Papers.arxiv_2210_00088.exampl_loss_sq_claimed_Kl_false` and repaired (`4 * B_Y`) by `Papers.arxiv_2210_00088.exampl_loss_sq_satA2_repaired`; see `## Formalization Notes`.
- `rmk1` (`Stat_learn_weak_dep_v28_bis.tex:412–418`, `arXiv:2210.00088`): partial-sum variance bound refuted by `Papers.arxiv_2210_00088.rmk1_variance_bound_false`; see `## Formalization Notes`.
- `prop1` (`Stat_learn_weak_dep_v28_bis.tex:372–387`, `arXiv:2210.00088`): exponential inequality refuted by `Papers.arxiv_2210_00088.prop1_false`; see `## Formalization Notes`.
- `th1` / `prob_R_R_n` (`Stat_learn_weak_dep_v28_bis.tex:395–406`, `arXiv:2210.00088`): uniform deviation bound refuted by `Papers.arxiv_2210_00088.th1_false`; see `## Formalization Notes`.
- `rem_R_hat_R` (`Stat_learn_weak_dep_v28_bis.tex:420–429`, `arXiv:2210.00088`): explicit uniform bound refuted by `Papers.arxiv_2210_00088.rem_R_hat_R_false`; see `## Formalization Notes`.
- `th2` / `prob_R_R_n_asymp` (`Stat_learn_weak_dep_v28_bis.tex:468–480`, `arXiv:2210.00088`): asymptotic concentration bound refuted by `Papers.arxiv_2210_00088.th2_false`; see `## Formalization Notes`.
- `prop2` / `bound_R_hat_R` / `bound_R_R` (`Stat_learn_weak_dep_v28_bis.tex:519–552`, `arXiv:2210.00088`): Proposition 2 parts (i) and (ii) refuted by `Papers.arxiv_2210_00088.prop2_part_i_false` and `Papers.arxiv_2210_00088.prop2_part_ii_false`; see `## Formalization Notes`.
- `L834` (`Stat_learn_weak_dep_v28_bis.tex:834`, `arXiv:2210.00088`): literal claim that the lag-$p$ process `(X_t, Y_t)` inherits the same $\theta$-weak dependence coefficients as `(Y_t, χ_t)` refuted for all $p \ge 1$ by `Papers.arxiv_2210_00088.lag_window_same_theta_coeff_false` and repaired via lag-shifted coefficients in `Papers.arxiv_2210_00088.theta_weak_dep_lag_window_process`; see `## Formalization Notes`.

Downstream results not formalized (depend on refuted `th1`, `rem_R_hat_R`, or `th2`): `prob_R_n_R` (`Stat_learn_weak_dep_v28_bis.tex:435–439`), `prob_R_R_n_abs` (`Stat_learn_weak_dep_v28_bis.tex:443–447`), and `prop_fast` (`prop_cond_n_fast`, `bound_R_hat_R_fast`, `bound_R_R_fast`, `Stat_learn_weak_dep_v28_bis.tex:560–591`).

## Module Map

- `Papers/arxiv_2210_00088.lean`: Root module exporting all paper modules.
- `Papers/arxiv_2210_00088/Defs.lean`: Product $\ell^1$ metrics, $\Lambda_{\alpha,\mathcal{K}}$, $\psi$-weak dependence, two-sided stationarity/ergodicity, population and empirical risks, `(A1)`–`(A4)`, Hölder spaces $\mathcal{C}^s(\overline{\mathcal{X}})$, $\mathcal{AC}$-$X(\mathcal{M}, f)$ models, kernel-based $\tau$-coefficients (`ProbabilityTheory.condDistrib`), and linear AR predictors.
- `Papers/arxiv_2210_00088/BernoulliWindowProcess.lean`: Two-sided i.i.d. Bernoulli product measure on `ℤ → Bool`, finite-cylinder probabilities, and ergodic uniform/dyadic moving-window processes.
- `Papers/arxiv_2210_00088/BernoulliWeakDependence.lean`: $(\Lambda_1, \kappa, \epsilon)$-weak dependence and `(A3)` moment bounds for uniform and dyadic Bernoulli window processes.
- `Papers/arxiv_2210_00088/TwoPointClipRamp.lean`: Two-point clipped-ramp and constant hypothesis classes, `(A1)`, `(A2)`, `(A4)` for $s = 1/2$, covering numbers, exact risks, and variance bounds.
- `Papers/arxiv_2210_00088/LearningRiskBounds.lean`: Covering-number equivalence, `lossSupLip` bounds, repaired squared-loss `(A2)` constant, weak-dependence modulus hierarchy, ERM consistency (`erm_consistency_of_finite_covering`), and uniform $\mathcal{O}(n)$ partial-sum variance bound (`bound_var_fast`).
- `Papers/arxiv_2210_00088/AffineCausalResults.lean`: Kernel-based $\tau$-coefficient $L^1$ finiteness, $\theta \le \tau$ comparisons (`tau_ge_theta_of_bdd_one`, `tau_ge_theta_of_monotone_sq`), boundedness of causal expansions and `(A1)`–`(A2)`, exact geometric and Riemannian decay rates (`acx_geometric_rate_bound`, `cond_under_WD_mu_two_of_exp_sqrt`, `acx_riemannian_rate_bound`, `riemannian_o_j_neg_two`).
- `Papers/arxiv_2210_00088/TauThetaCounterexamples.lean`: Necessity counterexamples (`tau_ge_theta_without_bdd_one_false`, `tau_ge_theta_monotone_false`) establishing the necessity of `‖g₁‖_∞ ≤ 1` and `StrictMono t` in `tau_ge_theta_of_bdd_one`.
- `Papers/arxiv_2210_00088/LinearARPredictors.lean`: `(A4)`, `(A1)`, and pre-compactness / finite covering numbers (`linearARPredictor_isCompact_of_isCompact`, `linearARPredictor_param_isCompact`) for linear AR and `(Lip_predict)` predictors, plus `exists_joint_standing_assumptions_witness`.
- `Papers/arxiv_2210_00088/LagThetaInheritance.lean`: Repaired hereditary $\theta$-weak dependence of lag-$p$ window processes preserving geometric and Riemannian decay rates (`theta_weak_dep_lag_window_process`), plus the counterexample refuting the literal same-coefficients claim of `L834` (`lag_window_same_theta_coeff_false`).
- `Papers/arxiv_2210_00088/RefutationsCore.lean`: Disproofs of `L297`, `exampl_loss` squared-loss Lipschitz constant, `rmk1`, `prop1`, `th1`, `rem_R_hat_R`, and `th2`.
- `Papers/arxiv_2210_00088/RefutationsProp2.lean`: Disproofs of Proposition 2 parts (i) and (ii).
