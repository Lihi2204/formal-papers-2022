# Simultaneous perturbation stochastic approximation: towards one-measurement per iteration

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2203.03075v1` (*Simultaneous perturbation stochastic
approximation: towards one-measurement per iteration* by Shiru Li, Yong Xia, and Zi Xu).

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing **Shiru Li,
Yong Xia, and Zi Xu**, *"Simultaneous perturbation stochastic approximation: towards
one-measurement per iteration"* (`arXiv:2203.03075v1`, submitted 2022-03-06,
`SPSA1-A-arxiv.tex`). Each discrepancy cites the exact compiled
location in `arXiv:2203.03075v1`, gives a machine-checked counterexample under the paper's standing
assumptions, and states the amended theorem formalized in Lean.

---

### 1. Asymptotic Covariance Conjugation Orientation in Proposition 2 ($P^T M P$ vs. $P M P^T$)

- **Source location (`arXiv:2203.03075v1`)**:
  - Section 2.2, Proposition 2 (`SPSA1-A-arxiv.tex`, lines 346 and 351–352);
  - Appendix D, Proof of Proposition 2 (`SPSA1-A-arxiv.tex`, line 723).
- **Note**:
  Proposition 2 chooses an orthogonal matrix $P$ satisfying
  $P H(x^*) P^T = a^{-1} \operatorname{diag}(\lambda_1, \dots, \lambda_n)$ (line 346) and states
  that $k^{\beta/2}(\hat{x}_k - x^*) \stackrel{w}{\longrightarrow} \mathscr{N}(\mu, \Sigma)$ with
  limiting covariance $P M P^T$ (line 351), where
  $M = \frac{1}{4} a^2 c^{-2} \sigma^2 \operatorname{diag}[(2\lambda_1 - \beta_+)^{-1}, \dots, (2\lambda_n - \beta_+)^{-1}]$.
  Changing to diagonalizing coordinates $Z_k = P(\hat{x}_k - x^*)$ yields the Fabian recursion in
  $Z_k$ whose limiting Gaussian covariance is $M$ (with rotated noise covariance $P Q P^T$).
  Mapping back via the inverse orthogonal transformation $\hat{x}_k - x^* = P^T Z_k$ pushes
  $\mathscr{N}(0, M)$ to $\mathscr{N}(0, P^T M P)$, not $\mathscr{N}(0, P M P^T)$.
- **Lean counterexamples**:
  In `Papers/arxiv_2203_03075/ErrataCounterexamples.lean`:
  - `Papers.arxiv_2203_03075.asymptotic_covariance_orthogonal_inversion` establishes
    $(P^T \text{ pushforward of } \mathscr{N}(0, M)) = \mathscr{N}(0, P^T M P)$.
  - `Papers.arxiv_2203_03075.asymptotic_covariance_transpose_counterexample` constructs the $2 \times 2$
    $\pi/4$ rotation `errataRotMatrix` with eigenvalues `![1, 2]` and rank-one covariance
    `Q = Matrix.diagonal ![1, 0]`, showing $(P^T M P)_{00} = 17/48 \neq 1/48 = (P M P^T)_{00}$,
    $(P^T M P)_{01} = -1/16 \neq 1/16 = (P M P^T)_{01}$, and hence
    $\mathscr{N}(0, P^T M P) \neq \mathscr{N}(0, P M P^T)$.
  - `Papers.arxiv_2203_03075.prop2_isotropic_covariance_transpose_counterexample` shows that even
    with isotropic noise covariance $Q = I$ (where $M = \operatorname{diag}(1/2, 1/4)$ is diagonal)
    and $H(x^*) = P^T \operatorname{diag}(1, 2) P$ satisfying $P H(x^*) P^T = \operatorname{diag}(1, 2)$,
    one still has $(P^T M P)_{01} = -1/8 \neq 1/8 = (P M P^T)_{01}$.
- **Formalized statement**:
  `Papers.arxiv_2203_03075.spsaProp2Cov` (`AsymptoticNormalityPrep.lean`) and Proposition 2
  (`Papers.arxiv_2203_03075.spsa1A_tendstoInDistribution`, `AsymptoticNormality.lean`) define the
  limiting covariance as $P^T M P$.

---

### 2. Inverted Assumption 2 vs. Assumption 6 Reference in Proposition 2

- **Source location (`arXiv:2203.03075v1`)**:
  - Section 2.2, line 338, Assumption 6 (lines 339–341; given the TeX label `ass2'` in
    `SPSA1-A-arxiv.tex`, which increments the `Assumption` counter from 5 to 6 and therefore
    compiles as **Assumption 6** in the PDF), and Proposition 2 (line 346, which compiles as
    *"and Assumption 2 holds as a replacement of Assumption 6"*);
  - Appendix D, Proof of Proposition 2, lines 710–722 (Lindeberg verification via $(2 + \delta)$-th
    moments).
- **Note**:
  Line 338 introduces Assumption 6 (internally labeled `ass2'`) as a $(2 + \delta)$-moment
  strengthening of Assumption 2, and Appendix D (lines 714–721) applies Hölder's inequality with
  $0 < \delta' < \delta/2$ to prove Fabian's Lindeberg condition `(2.2.3)`. However, line 346 in
  Proposition 2 reverses the intended substitution by writing *"Assumption 2 holds as a replacement
  of Assumption 6"*. Even when all remaining standing hypotheses of Proposition 2 hold—including
  Proposition 1 convergence $\hat{x}_k \to x^*$ a.s., convergent conditional noise variance
  $E[(\varepsilon_k^+ - \varepsilon_k^-)^2 \mid \mathscr{F}_k] \to \sigma^2$ a.s., and
  equicontinuous conditional noise variances—Assumption 2 does not imply either Assumption 6 or
  Fabian's unconditional Lindeberg condition `(2.2.3)` used in Appendix D.
- **Lean counterexample**:
  In `Papers/arxiv_2203_03075/ErrataAssump2Model.lean`,
  `Papers/arxiv_2203_03075/ErrataAssump2Cond.lean`, and
  `Papers/arxiv_2203_03075/ErrataAssump2Counterexample.lean`:
  - The 1-dimensional potential `errataLogCoshF x = Real.log (Real.cosh (x 0))` on
    `EuclideanSpace ℝ (Fin 1)` with rare-spike noise `errataAssump2EpsPlus k` taking values
    $\pm\sqrt{k+1}$ with probability $\frac{1}{k+1}$ and $\pm 1$ otherwise (and $\varepsilon_k^- = 0$),
    step sizes $a_k = \frac{1}{2} k^{-1}$ and $c_k = \frac{1}{2} k^{-1/4}$ ($k \ge 1$), satisfies
    every standing hypothesis of Proposition 2 under Assumption 2 (`errataAssump2_hasBoundedSpsaNoise`,
    `errataAssump2_eps_condExp` giving $E[(\varepsilon_k^+ - \varepsilon_k^-)^2 \mid \mathscr{F}_k] = 2 - \frac{1}{k+1} \to 2$,
    `errataAssump2_hasEquicontinuousCondVar`, `errataAssump2_tendsto_ae`, and the joint bundle
    `Papers.arxiv_2203_03075.assump2_replacement_counterexample`),
  - yet for every $\delta > 0$, $E[|\varepsilon_k^+|^{2+\delta}] \ge \frac{1}{2}(k+1)^{\delta/2} \to \infty$
    (`Papers.arxiv_2203_03075.errataAssump2_not_hasBoundedSpsaNoiseMoment`) and Fabian's
    Lindeberg integral at $r = 1/4$ stays bounded below by $9/32$ for all $k \ge 256$
    (`Papers.arxiv_2203_03075.errataAssump2_not_lindeberg`).
- **Formalized statement**:
  `Papers.arxiv_2203_03075.spsa1A_tendstoInDistribution` assumes the uniform $(2+\delta)$-moment
  condition `HasBoundedSpsaNoiseMoment` (Assumption 6) alongside explicit conditional variance
  convergence `hσ_lim`.

---

### 3. Implicit Strict Hessian Positivity ($\lambda_i > 0$) When $\alpha < 1$

- **Source location (`arXiv:2203.03075v1`)**:
  - Section 2.2, Assumption 4 (`SPSA1-A-arxiv.tex`, lines 320–322) and Proposition 2
    (lines 346 and 352: *"with $\beta_+ = \beta < 2\min_i \lambda_i$ if $\alpha = 1$ and $\beta_+ = 0$ if $\alpha < 1$"*).
- **Note**:
  When $\alpha = 1$, Proposition 2 explicitly imposes $\beta_+ = \beta < 2 \min_i \lambda_i$
  (forcing $\lambda_i > \beta/2 > 0$). When $\alpha < 1$, Proposition 2 sets $\beta_+ = 0$ without
  stating $\beta_+ < 2 \min_i \lambda_i$ (i.e., $\lambda_i > 0$). Assumption 4 (asymptotic stability
  of $x^*$ for $\dot{\phi}(t) = -\nabla f(\phi(t))$) together with $C^3$ regularity at $x^*$ does not
  prevent $H(x^*) = 0$: at a degenerate stable equilibrium with $\lambda_i = 0$, both
  $(2\lambda_i - \beta_+)^{-1} = 0^{-1}$ in $M$ and $(a H(x^*) - \frac{1}{2}\beta_+ I)^{-1}$ in
  $\mu$ fail to be invertible.
- **Lean counterexamples**:
  In `Papers/arxiv_2203_03075/ErrataCounterexamples.lean`:
  - `Papers.arxiv_2203_03075.quarticPotential_zero_hessian_eigenvalue` constructs
    $f(x) = \frac{1}{4}\|x\|^4$ (`ProbabilityTheory.quarticPotential`) on `EuclideanSpace ℝ (Fin 2)`
    with explicit forward gradient semiflow `quarticGradientSemiflow`, proving that $x^* = 0$ is
    Lyapunov stable and globally attractive under $\dot{\phi} = -\nabla f(\phi)$ (satisfying
    Assumption 4), yet `Optimization.hessianMatrix f 0 = 0`, so every Hermitian eigenvalue
    $\lambda_i = 0$ fails $0 < 2 \lambda_i$.
  - `Papers.arxiv_2203_03075.quarticPotential_scaled_diagonalization_zero_eigenvalues` verifies
    that under `P * hessianMatrix f 0 * Pᵀ = a⁻¹ • Matrix.diagonal lam` (`a > 0`), every `lam i = 0`.
- **Formalized statement**:
  `Papers.arxiv_2203_03075.spsa1A_tendstoInDistribution` enforces `∀ i, spsaBetaPlus α γ < 2 * lam i`
  for all $\alpha \in (0, 1]$, requiring $\lambda_i > 0$ when $\alpha < 1$ and $2\lambda_i > \beta$
  when $\alpha = 1$.

---

### 4. Minor Proof and Display Notes

- **Boundedness claim in Appendix D (`SPSA1-A-arxiv.tex`, line 697)**:
  Line 697 describes $\hat{g}_k \hat{\xi}_k^T + \hat{\xi}_k \hat{g}_k^T + \hat{\xi}_k \hat{\xi}_k^T$
  as bounded when deducing
  $k^{-2\gamma} E[(1 + \rho_k)^{-2}(\hat{g}_k \hat{\xi}_k^T + \hat{\xi}_k \hat{g}_k^T + \hat{\xi}_k \hat{\xi}_k^T) \mid \hat{x}_k] \to 0$.
  Because $\hat{g}_k$ has factor $(2 c_k)^{-1} = (2 c)^{-1} k^\gamma$, the cross-terms grow at rate
  $O(k^\gamma)$; multiplying by $k^{-2\gamma}$ still drives the conditional expectation to $0$ at
  rate $O(k^{-\gamma})$, proved cleanly in `condExp_spsa1ADir_split_and_rem_zero`
  (`Papers/arxiv_2203_03075/ConditionalCovarianceDecomp.lean`) and `ConditionalCovariance.lean`.
- **Display grouping in Appendix D (`SPSA1-A-arxiv.tex`, line 671)**:
  Line 671 writes $-\frac{1}{6} a c^2 \{L_{lll}^{(3)}(x^*) + \dots\}$ using `{...}` (invisible TeX
  grouping braces) rather than square brackets `[...]` as in Proposition 2 (line 361); the intended
  parenthesization is formalized in `spsaCubicBiasLimit` and `spsaProp2Mean`.
- **Automatic positivity $\beta = \alpha - 2\gamma > 0$ (`AsymptoticNormality.lean`)**:
  Proposition 2 lists $\beta = \alpha - 2\gamma > 0$ as an explicit assumption alongside
  Assumption 1; `Papers.arxiv_2203_03075.beta_pos_of_isSpsa1AGainSchedule` shows that
  $\alpha - 2\gamma > 0$ already follows automatically from $\sum_{k} (a_k / c_k)^2 < \infty$
  and $\sum_k a_k = \infty$ when $a_k = a / k^\alpha$ and $c_k = c / k^\gamma$.

## Source & Attribution

- **Title**: *Simultaneous perturbation stochastic approximation: towards one-measurement per iteration*
- **Author(s)**: Shiru Li, Yong Xia, Zi Xu
- **Copyright**: Copyright © 2022 Shiru Li, Yong Xia, Zi Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.03075 (`arXiv:2203.03075v1`, submitted 2022-03-06); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2203_03075.lean` and `Papers/arxiv_2203_03075/*.lean`) and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint `arXiv:2203.03075v1`.
- **Non-Endorsement**: No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, algorithmic update steps, lemmas, propositions, and proof arguments in
the compiled LaTeX manuscript (`SPSA1-A-arxiv.tex`, Sections 1–2 and
Appendices A–D) are formalized in Lean 4 under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external megatheorem axioms, and zero
unproven conjecture hypotheses:

- **Algorithm 1 & Half-Space Combinatorics (Section 2 & Appendix A)**:
  Simultaneous perturbation gradient estimator `spsaGradEst`, scalar half-space gain `spsa1ARho`,
  adaptive gain `spsa1ARhoK`, uniform half-space averaging `inv_card_smul_sum_halfSpaceSigns_eq`,
  Lemma 1 (`condExp_xiHat_given_xHat`, `condExp_dir_given_xHat_eq_detGradAvg`),
  martingale-difference noise `isMartingaleDifference_spsaNoise`, and the `(GRM)` recursion
  `spsa1AStep_decomposition`.
- **Third-Order Bias Analysis (Section 2 & Appendix B)**:
  Exact third-order Fréchet integral remainder `spsaDetGradAvg_sub_gradient_eq_cubic_integral`,
  Lemma 2 (`norm_spsaDetGradAvg_sub_gradient_le`, `spsaBias_bigO_sq`,
  `spsaBias_bigO_sq_of_coord_bound`, `tendsto_spsaBias_zero`), and the rescaled cubic bias limit
  `spsaCubicBiasLimit` / `tendsto_inv_sq_smul_spsaBias_ae`.
- **Strong Convergence (Section 2.2 & Appendix C)**:
  Assumptions 1–5, noise second-moment and Kushner–Clark bounds
  (Equation (5), `ae_isKushnerClarkNoise_spsaNoise`), local-neighborhood ODE pseudotrajectory
  tracking without global Lipschitz assumptions (`PaperLib.Probability.StochasticApproximation.AsymptoticNormality`),
  and Proposition 1 (`spsa1A_tendsto_ae`: almost-sure convergence $\hat{x}_k \to x^*$).
- **Asymptotic Normality (Section 2.2 & Appendix D)**:
  Assumption 6 (`HasBoundedSpsaNoiseMoment`), equicontinuous conditional noise
  variance (`HasEquicontinuousSpsaCondVar`), conditional covariance limit
  $E[V_k V_k^T \mid \mathscr{F}_k] \to \frac{1}{4} c_0^{-2} \sigma^2 I$ (`condExp_spsaScaledNoise_mul_tendsto`),
  Lindeberg verification (`spsaScaledNoise_lindeberg`), automatic $\beta = \alpha - 2\gamma > 0$
  (`beta_pos_of_isSpsa1AGainSchedule`), and Proposition 2
  (`spsa1A_tendstoInDistribution`: $k^{\beta/2}(\hat{x}_k - x^*) \stackrel{w}{\longrightarrow} \mathscr{N}(\mu, \Sigma)$
  via `PaperLib.Probability.StochasticApproximation.LinearizedRecursion`).
- **Joint Non-Vacuity Model & Spall Gain Schedules**:
  Verification of Assumption 1 for Spall's standard gain schedules `a_k = a₀ / (k + 1 + A)^α`,
  `c_k = c₀ / (k + 1)^γ` (`spall_isSpsa1AGainSchedule`) and construction of a complete
  two-dimensional probability space, filtration, and rotated anisotropic quadratic model
  simultaneously witnessing Propositions 1 and 2 (`spsa1A_prop1_prop2_joint_witness`) with nonzero
  initial state $\hat{x}_0 \neq 0$, noise variance $\sigma^2 = 2 > 0$, and nondegenerate limiting
  covariance $\Sigma \neq 0$.

Section 3 (Figures 1–3, Tables 1–5, Tests I–II covering Rosenbrock, Beale, Powell singular, and
nonlinear parameter-estimation numerical experiments) reports empirical benchmark results and
simulation plots/tables (the external `.eps` plot files are not included in the arXiv source
archive) rather than mathematical theorems.

## Module Map

### Paper Modules (`namespace Papers.arxiv_2203_03075`)

| Paper Section / Label (`arXiv:2203.03075v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sign cube `{-1, 1}^n`, `ρ`, `ρ_k`, Rademacher law | `Papers.arxiv_2203_03075.SignCube` | `spsa1ARho`, `spsa1ARhoK`, `signVectors`, `halfSpaceSigns`, `inv_card_smul_sum_halfSpaceSigns_eq`, `rademacherSignVecMeasure` |
| Section 2 (Algorithm 1, Equation (1)), Lemma 1, Appendix A | `Papers.arxiv_2203_03075.Algorithm` | `spsaGradEst`, `spsa1AHalfStep`, `spsa1AStep`, `spsa1ADir`, `condExp_xiHat_given_xHat`, `condExp_dir_given_xHat_eq_detGradAvg`, `spsaDetGradAvg`, `spsaBias`, `spsaNoise`, `isMartingaleDifference_spsaNoise`, `spsa1AStep_decomposition` |
| Lemma 2, Appendix B & cubic bias limit | `Papers.arxiv_2203_03075.Bias` | `spsaDetGradAvg_sub_gradient_eq_cubic_integral`, `norm_spsaDetGradAvg_sub_gradient_le`, `spsaCubicBiasLimit`, `spsaBias_bigO_sq`, `spsaBias_bigO_sq_of_coord_bound`, `tendsto_spsaBias_zero`, `tendsto_inv_sq_smul_spsaBias_ae` |
| Section 2.2 (Assumptions 1–5, Proposition 1), Appendix C (Equation (5)) | `Papers.arxiv_2203_03075.StrongConvergence` | `IsSpsa1AGainSchedule`, `HasBoundedSpsaNoise`, `IsAsymptoticallyStableEquilibrium`, `HasUniformThirdDerivAlongIterates`, `IsBoundedAndVisitsBasinIO`, `integral_norm_spsaNoise_sq_le`, `ae_isKushnerClarkNoise_spsaNoise`, `spsa1A_tendsto_ae` |
| Assumption 6, limiting parameters, averaged Hessian, Lindeberg | `Papers.arxiv_2203_03075.AsymptoticNormalityPrep` | `HasBoundedSpsaNoiseMoment`, `spsaBetaPlus`, `spsaProp2Mean`, `spsaProp2Cov`, `posSemidef_spsaProp2Cov`, `spsaScaledNoise`, `spsaAvgHessian`, `spsaTruncAvgHessian`, `spsaScaledNoise_lindeberg` |
| Equicontinuous conditional variance (Proposition 2, lines 346–348, Appendix D) | `Papers.arxiv_2203_03075.ConditionalVarLimit` | `HasEquicontinuousSpsaCondVar`, `condExp_deltaEps_sq_mul_inv_xi_tendsto`, `condExp_deltaF_abs_and_sq_tendsto_zero` |
| Appendix D (Equation (6), lines 675–709) covariance splitting | `Papers.arxiv_2203_03075.ConditionalCovarianceDecomp` | `spsa1ADir_L2_integrabilities`, `condExp_spsaScaledNoise_mul_eq_sub`, `condExp_spsa1ADir_split_and_rem_zero` |
| Fabian condition `(2.2.2)` conditional covariance convergence | `Papers.arxiv_2203_03075.ConditionalCovariance` | `condExp_spsaScaledNoise_mul_tendsto` |
| Step-scaling ratios, linearization algebra, Fabian contraction | `Papers.arxiv_2203_03075.AsymptoticNormalityLin` | `alpha_le_one_of_isSpsa1AGainSchedule`, `ratio_rpow_tendsto_one`, `rpow_alpha_mul_ratio_sub_one_tendsto`, `spsaProp2Mean_eq_diag_inv`, `spsaProp2Cov_eq_cauchyWeighted`, `fabian_error_contraction_tendsto_zero` |
| Section 2.2 (Proposition 2), Appendix D CLT | `Papers.arxiv_2203_03075.AsymptoticNormality` | `beta_pos_of_isSpsa1AGainSchedule`, `spsa1A_tendstoInDistribution` |
| Counterexamples for Proposition 2 orientation & Hessian discrepancies | `Papers.arxiv_2203_03075.ErrataCounterexamples` | `asymptotic_covariance_orthogonal_inversion`, `asymptotic_covariance_transpose_counterexample`, `prop2_isotropic_covariance_transpose_counterexample`, `quarticPotential_zero_hessian_eigenvalue`, `quarticPotential_scaled_diagonalization_zero_eigenvalues` |
| Rare-spike 1D SPSA1-A probability model (Assumption 2 vs. Assumption 6) | `Papers.arxiv_2203_03075.ErrataAssump2Model` | `errataLogCoshF`, `errataLogCoshFlow`, `ErrataAssump2Omega`, `errataAssump2P`, `errataAssump2Filt`, `errataAssump2EpsPlus`, `errataAssump2XHat`, `errataEpsPlus_moments`, `errataAssump2_xi_law` |
| Adaptedness, conditional moments, and equicontinuous variance for rare-spike model | `Papers.arxiv_2203_03075.ErrataAssump2Cond` | `errataAssump2_adapted`, `errataAssump2_xi_indep`, `errataAssump2_eps_condExp`, `errataAssump2_hasEquicontinuousCondVar`, `errataAssump2_xiHat_supp_and_cond` |
| Counterexample refuting Assumption 2 replacement of Assumption 6 in Proposition 2 | `Papers.arxiv_2203_03075.ErrataAssump2Counterexample` | `errataAssump2_hasBoundedSpsaNoise`, `errataAssump2_isBoundedAndVisitsBasinIO`, `errataAssump2_hasUniformThirdDeriv`, `errataAssump2_tendsto_ae`, `errataAssump2_not_hasBoundedSpsaNoiseMoment`, `errataAssump2_not_lindeberg`, `assump2_replacement_counterexample` |
| Spall schedules (Equations (2)–(3)) & concrete probability model | `Papers.arxiv_2203_03075.WitnessModel` | `spall_isSpsa1AGainSchedule`, `witnessF`, `witnessFlow`, `witnessP`, `witnessFiltration`, `witnessXHat`, `witness_isSpsa1AGainSchedule`, `witnessXi_law`, `witness_adapted`, `witness_xi_indep`, `witness_eps_condExp`, `witness_hasEquicontinuousCondVar`, `witness_xiHat_supp_and_cond` |
| Joint non-vacuity witness for Propositions 1 and 2 | `Papers.arxiv_2203_03075.Witness` | `witness_isBoundedAndVisitsBasinIO`, `witness_hasBoundedSpsaNoiseMoment`, `spsa1A_prop1_prop2_joint_witness` |
| Top-level paper export | `Papers.arxiv_2203_03075` | Re-exports all 16 `Papers.arxiv_2203_03075` modules |

### Reusable Stochastic Approximation Infrastructure (`PaperLib`)

- `PaperLib.Probability.StochasticApproximation.AsymptoticNormality`: local-neighborhood
  Benaïm–Kushner–Clark Grönwall ODE tracking (`isAsymptoticPseudotrajectory_interpolatedPath_of_locallyLipschitz`),
  uniform local attraction (`uniformlyAttracts_singleton_of_isAsymptoticallyStable`), and
  discrete-to-ODE equilibrium convergence (`tendsto_of_isAsymptoticallyStable_ode_noise`).
- `PaperLib.Probability.StochasticApproximation.FabianArray`: deterministic diagonal
  step-product weights (`fabianStepWeight`), Toeplitz and supremum weight limits, Cauchy-weighted
  matrices (`cauchyWeightedMatrix`), and Fabian's diagonal martingale-array CLT
  (`fabian_diagonal_array_tendstoInDistribution`).
- `PaperLib.Probability.StochasticApproximation.LinearizedStability`: previsible
  stopping-time $L^2$ contraction stability and Slutsky transfer for perturbed linearized
  recursions (`tendstoInMeasure_sub_of_linearized_recursion_withRef`,
  `tendstoInDistribution_of_linearized_recursion_withRef`).
- `PaperLib.Probability.StochasticApproximation.LinearizedRecursion`: uniform $L^2$
  second-moment bound (`integral_norm_sq_fabianDiagIter_le`) and Fabian's central limit theorem for
  perturbed linearized multivariate stochastic approximation recursions
  (`fabian_linearized_tendstoInDistribution`).
