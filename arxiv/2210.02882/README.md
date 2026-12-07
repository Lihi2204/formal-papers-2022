# Scaling up Stochastic Gradient Descent for Non-convex Optimisation (`arXiv:2210.02882v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Saad Mohamad, Hamad Alamri, and Abdelhamid Bouchachia, *Scaling up Stochastic Gradient Descent for Non-convex Optimisation* (`arXiv:2210.02882v1`, compiled source `DPSGD_main.tex`), proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms or `sorry`s.

## Formalization Notes

The notes below record mathematical statement discrepancies identified between compiled claims in Saad Mohamad, Hamad Alamri, and Abdelhamid Bouchachia, *Scaling up Stochastic Gradient Descent for Non-convex Optimisation* (`arXiv:2210.02882v1`, `DPSGD_main.tex`) and the assumptions explicitly stated there. Each item is accompanied by compiling genuine-carrier counterexamples in [`ErrataWitnesses.lean`](Papers/arxiv_2210_02882/ErrataWitnesses.lean) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and by an amended theorem with sharp hypotheses.

### 1. Lemma 1 (`DPSGD_main.tex`, Section 6, Eqs. (14)–(15), lines 609–618, and Assumption 1, line 285)

1. **Strict inequality in Eq. (14) (line 611).**
   - *Original claim:* $\mathbb{E}_t[q(\hat{\boldsymbol u}_{t,m,j})] < \mu \mathbb{E}_t[q(\hat{\boldsymbol u}_{t,m,j+1})]$ (strict inequality).
   - *Counterexample:* On the $1$-smooth non-constant objective $f(x) = 1 - \cos(x_0)$ initialized at the stationary point $v_0 = 0$, all standing assumptions and Eq. (15) hold with positive denominator, yet both expectations equal $0$ (`errata_lemma1_strict_lt_counterexample` in [`ErrataWitnesses.lean`](Papers/arxiv_2210_02882/ErrataWitnesses.lean)).

2. **Missing positivity, $\mu > 1$, and $\eta \ge 0$ guards in Eq. (15) (line 615).**
   - *Original claim:* Requires only $(1 - \eta - \frac{9\eta(D+1)L^2(\mu^{D+1}-1)}{\mu-1})^{-1} \le \mu$ without explicitly requiring positivity of the denominator.
   - *Counterexample:* On $f(x) = 1 - \cos(x_0)$ with $v_0 = (\pi/2)e_0$, $\eta = \pi/2$, and $\mu = 2$, the denominator $1 - 5\pi$ is negative so its reciprocal is negative $\le 2$, yet $\mathbb{E}[q(\hat u_0)] = 1$ and $\mathbb{E}[q(\hat u_1)] = 0$ (`errata_lemma1_neg_denom_counterexample` in [`ErrataWitnesses.lean`](Papers/arxiv_2210_02882/ErrataWitnesses.lean)).

3. **Average smoothness vs. componentwise $L$-smoothness (Assumption 1, line 285 vs. Section 6 proof of Theorem 1, line 637).**
   - *Original claim:* Assumption 1 requires Lipschitz gradients only for the empirical average $f = \frac{1}{n}\sum_{i=1}^n f_i$, whereas the proof of Lemma 1 compares $\nabla f_i(\hat{\boldsymbol u}_{t,m,j})$ and $\nabla f_i(\hat{\boldsymbol u}_{t,m,j+1})$ term-by-term.
   - *Counterexample:* With $n = 2$ and oscillatory canceling components $f_0 = -f_1$ ($f \equiv 0$ is $1$-smooth), all standing assumptions and Eq. (15) hold with positive denominator, yet at $v_0 = 0$ we have $\mathbb{E}[q(\hat u_0)] = 1$ and $\mathbb{E}[q(\hat u_1)] = 0$ (`errata_lemma1_avg_smooth_only_counterexample` in [`ErrataWitnesses.lean`](Papers/arxiv_2210_02882/ErrataWitnesses.lean)).

- **Amended formulation:** [`condExp_meanGradNormSq_le`](Papers/arxiv_2210_02882/LocalReadBound.lean) and [`integral_meanGradNormSq_le`](Papers/arxiv_2210_02882/LocalReadBound.lean) establish the non-strict bound $\le$ assuming componentwise $L$-smoothness, $\mu > 1$, $\eta \ge 0$, and positivity of the denominator in Eq. (15).

### 2. Theorem 1 (`DPSGD_main.tex`, Section 3.3, Eqs. (7)–(8), lines 324–339; Section 6 proof of Theorem 1, lines 633–635 and 665)

1. **Anisotropic diagonal polarization step in the proof of Theorem 1 (Section 6, lines 633–635).**
   - *Original claim:* For diagonal $S \succ 0$ with eigenvalues in $[\alpha, 1]$, $-\langle a, S g\rangle = -\frac{1}{2}(\|a\|_S^2 + \|g\|_S^2 - \|a - g\|_S^2)$ is bounded above by $-\frac{\alpha}{2}(\|a\|^2 + \|g\|^2 - \|a - g\|^2)$.
   - *Counterexample:* Pulling $\alpha$ out of the negative term $-\|a - g\|_S^2$ fails when $S$ is anisotropic: for $S = \mathrm{diag}(1/2, 1)$ ($\alpha = 1/2$), $a = (0, 1)$, and $g = (0, -1)$, we obtain $-\langle a, S g\rangle = 1 > 1/2 = -\frac{\alpha}{2}(\|a\|^2 + \|g\|^2 - \|a - g\|^2)$ (`errata_thm1_proof3_anisotropic_counterexample` in [`ErrataWitnesses.lean`](Papers/arxiv_2210_02882/ErrataWitnesses.lean)).
   - *Amended bound:* [`neg_inner_posDefDiag_le`](Papers/arxiv_2210_02882/Defs.lean) bounds the subtracted term using $S_{k,k} \le 1$, giving $-\langle a, S g\rangle \le -\frac{\alpha}{2}\|a\|^2 - \frac{\alpha}{2}\|g\|^2 + \frac{1}{2}\|a - g\|^2$; this produces the $(1 - \alpha) V^2$ mask variance terms and doubles the step-size weight on the drift stability condition.

2. **Random-mask variance contribution in the proof of Theorem 1 (Section 6, line 665).**
   - *Original claim:* The per-step variance $\mathbb{E}\|S_{t,m,b}\nabla f_i(\hat u) - S\nabla f(\hat u)\|^2$ is bounded solely by $\sigma^2$.
   - *Counterexample:* For $n = 1$ ($\sigma = 0$) on $f(x) = 1 - \cos(x_0)$ with independent Bernoulli($1/2$) write masks $S_{0,0,0} \in \{0, I_1\}$ ($S = \frac{1}{2}I_1$, $\alpha = 1/2$), we have $\|\nabla f(v_0)\|^2 = 1$ at $v_0 = (\pi/2)e_0$ yet $\mathbb{E}\|S_{0,0,0}\nabla f_0(v_0) - S\nabla f(v_0)\|^2 = \frac{1}{4}\|\nabla f(v_0)\|^2 > 0$ (`errata_thm1_random_mask_variance_pos` in [`ErrataWitnesses.lean`](Papers/arxiv_2210_02882/ErrataWitnesses.lean)). Adding $(1 - \alpha) V^2$ gives the sharp variance bound [`integral_martingale_diff_norm_sq_le_var_add`](Papers/arxiv_2210_02882/LocalReadBound.lean).

3. **Literal ergodic bound and stability threshold of Theorem 1 (lines 324–339).**
   - *Original claim:* Omitting the instantaneous stability term $2 L M \tilde B \eta \rho_t$ in Eq. (7) and using the unweighted drift sum $\sum_{b < \tilde B} \mu(\mu^b - 1)/(\mu - 1)$ with unit prefactors on the delay and noise terms yields the literal Theorem 1 bound.
   - *Counterexample:* On $f(x) = 1 - \cos(x_0)$ with $v_0 = (\pi/2)e_0$, $M = 100$, $\tilde B = 1$, $T = 1$, $D = 0$, $D' = 1$, $\eta = 1/20$, $\mu = 2$, $\rho_0 = 2$, and $\rho_{t \ge 1} = 1/100$, all literal hypotheses of Theorem 1 hold with positive denominator in Eq. (8), yet the ergodic LHS is $1 > 3/10$ (`errata_thm1_literal_bound_counterexample` in [`ErrataWitnesses.lean`](Papers/arxiv_2210_02882/ErrataWitnesses.lean)).

- **Amended formulation:** [`dpsgd_weighted_grad_sum_bound`](Papers/arxiv_2210_02882/Convergence.lean), [`dpsgd_ergodic_grad_bound`](Papers/arxiv_2210_02882/Convergence.lean), and [`dpsgd_ergodic_grad_bound_var_add`](Papers/arxiv_2210_02882/Convergence.lean) include the full stability condition $2 L M \tilde B \eta \rho_t + 4 M^2 \tilde B^2 \eta^2 L^2 \rho_t D' \sum_{k=1}^{D'} \rho_{t+k} \le 1$, the $b$-weighted drift sum $\sum_{b < \tilde B} b\,\mu(\mu^b - 1)/(\mu - 1)$, the random-mask variance $\sigma^2 + (1-\alpha)V^2$, and the factor-$2$ delay/noise coefficients.

### 3. Corollary 1 (`DPSGD_main.tex`, Section 3.3, Eqs. (9)–(11), lines 345–358; Section 6 proof of Corollary 1, line 717)

1. **Incompatibility of $0 < \mu < 1$ with Eq. (8) (line 350).**
   - *Original claim:* Corollary 1 assumes $0 < \mu < 1$ (carried from a sign slip in the expression for $A$) while invoking Theorem 1 and Eq. (8).
   - *Proof of impossibility:* Whenever $0 < \mu < 1$, $\eta \ge 0$, $L > 0$, and the denominator in Eq. (8) is positive, the denominator lies in $(0, 1]$ so its reciprocal is $\ge 1 > \mu$, contradicting Eq. (8) (`errata_cor1_mu_lt_one_impossible` in [`ErrataWitnesses.lean`](Papers/arxiv_2210_02882/ErrataWitnesses.lean)).

2. **Failure of the literal Corollary 1 bound (lines 345–358).**
   - *Original claim:* With $\mu \in (0, 1)$ and the literal constant $A = L V^2 (1/\alpha + 1/\alpha^2 + 2L\mu/((1-\mu)\alpha))$ and thresholds of Eq. (10), the ergodic average is at most $3 A \sqrt{\Delta / (T M \tilde B)}$.
   - *Counterexample:* On $f(x) = 1 - \cos(x_0)$ with $v_0 = (\pi/2)e_0$, $\mu = 1/2$, $M = 1$, $\tilde B = 1000$, $D = D' = 0$, and $T = 1$, all literal Corollary 1 hypotheses hold ($A = 4$), yet the LHS is $1 > 12/\sqrt{1000}$ (`errata_cor1_literal_bound_counterexample` in [`ErrataWitnesses.lean`](Papers/arxiv_2210_02882/ErrataWitnesses.lean)).

3. **Missing $+1$ constant when $A < 1$ in Eq. (11) and its Section 6 derivation (lines 357 and 717).**
   - *Original claim:* Rewriting $2 A + 1$ as $3 A$ in the proof of Corollary 1 (Section 6, line 717) assumes $A \ge 1$ implicitly; when $A < 1$, $2A + 1 > 3A$.
   - *Counterexample:* On $n = 2$ with $f_i(x) = \frac{1}{1000}(1 - \cos x_0 \pm \sin x_0)$ ($L = V = 1/500$, $\sigma = 1/1000$, $M = \tilde B = 1$, $D = D' = 0$, $\alpha = 1$, $\mu = 2$, $A = 2 \times 10^{-8} < 1$, $T = 2$, $v_0 = (2 \times 10^{-7})e_0$), all amended assumptions and stability $T$-thresholds hold, yet the ergodic average exceeds $3 A \sqrt{\Delta / 2}$ (`errata_cor1_small_A_counterexample` in [`ErrataWitnesses.lean`](Papers/arxiv_2210_02882/ErrataWitnesses.lean)).

- **Amended formulation:** [`dpsgd_ergodic_rate_equal_lr`](Papers/arxiv_2210_02882/ConvergenceRate.lean) proves the general rate $(2A + 1)\sqrt{\Delta / (T M \tilde B)}$ using `dpsgdEqualLrConst`, $\mu > 1$, and the $16$/$8$ stability thresholds on $T$; [`dpsgd_ergodic_rate_equal_lr_of_one_le`](Papers/arxiv_2210_02882/ConvergenceRate.lean) recovers $3A\sqrt{\Delta / (T M \tilde B)}$ when $1 \le A$.

### 4. Section 3.4 Specialization at $T = 1$ (`DPSGD_main.tex`, line 365)

- *Original claim:* Setting $T = 1$ (and $M = 1$, $D' = 0$, $\tilde B = p B$) in Corollary 1 is described as achieving convergence rate $O(1/\sqrt{p B})$ (increasing $p$ or $B$ alone).
- *Counterexample:* At $T = 1$, the single-round ergodic average equals $\|\nabla f(v_0)\|^2$, which is independent of $p$ and $B$: on $f(x) = 1 - \cos(x_0)$ at $v_0 = (\pi/2)e_0$, $\|\nabla f(v_0)\|^2 = 1 > C/\sqrt{p B}$ for every $C > 0$, every $p B > C^2$, and every step size (`errata_sec34_T_eq_one_counterexample` in [`ErrataWitnesses.lean`](Papers/arxiv_2210_02882/ErrataWitnesses.lean)). Convergence with $p B \to \infty$ at $T = 1$ can only hold if $\Delta = f(v_0) - f(v_*)$ shrinks sufficiently to satisfy the threshold conditions `hT1` and `hT3`.
- **Amended formulation:** [`dpsgd_lockfree_parallel_specialization`](Papers/arxiv_2210_02882/ScalingAnalysis.lean) establishes the $O(1/\sqrt{T p B})$ rate for any $T \ge 1$ satisfying the repaired stability thresholds.

## Source & Attribution

- **Title**: *Scaling up Stochastic Gradient Descent for Non-convex Optimisation*
- **Author(s)**: Saad Mohamad, Hamad Alamri, Abdelhamid Bouchachia
- **Copyright**: Copyright © 2022 Saad Mohamad, Hamad Alamri, Abdelhamid Bouchachia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.02882 (`arXiv:2210.02882v1`); arXiv stat.ML (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizations are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) on canonical `Mathlib` and `TauCeti` types (`EuclideanSpace ℝ (Fin d)`, `gradient`, `TauCeti.HasLipschitzGrad`, `Matrix`, `MeasureTheory.Filtration`, `MeasureTheory.condExp`, `ProbabilityTheory.Indep`/`iIndepFun`, `MeasureTheory.Measure.infinitePi`, and `InformationTheory.klDiv`), strictly inside `namespace Papers.arxiv_2210_02882`.

- **Mathematical scope covered**: Sections 1, 3.2–3.4, 4.1 (Eq. (13)), 6 (Lemma 1, Theorem 1, Corollary 1 proofs), 7 (DPSVI), and 8 (HSA2C and communication-time bounds).
- **Statement repairs**: Where literal claims in `arXiv:2210.02882v1` admit counterexamples (Lemma 1, Theorem 1, Corollary 1, and the $T = 1$ remark in Section 3.4), the main development proves amended theorems with sharp hypotheses and constants, and `ErrataWitnesses.lean` provides compiling genuine-carrier counterexamples to the unamended statements (see `## Formalization Notes`).
- **Empirical benchmark boundary**: Experimental training runs and figures in Section 4 (NYTimes LDA speed-up plots Figs. 1–4 and Atari 2600 HSA2C runtime curves Figs. 5–7) are empirical evaluations outside the scope of mathematical theorem formalization; the theoretical step-size scaling law (Eq. (13)) and communication-overhead inequalities (Section 8.2) appearing in those sections are formalized.

## Module Map

| Module | Source Coverage | Key Declarations |
| --- | --- | --- |
| [`Papers/arxiv_2210_02882.lean`](Papers/arxiv_2210_02882/) | Top-level entry point | Exports all 11 formalization modules |
| [`Defs.lean`](Papers/arxiv_2210_02882/Defs.lean) | Sec. 1 (Eq. (1)), Sec. 3.2 (Eqs. (2)–(6)), Sec. 6 diagonal polarization bound | `empiricalObj`, `meanGradNormSq`, `empirical_grad_variance_eq`, `IsBinaryDiag`, `diagQuadForm`, `neg_inner_posDefDiag_le`, `localWriteFieldSeq`, `localWriteSeq`, `localReadSeq` |
| [`SyntheticProcess.lean`](Papers/arxiv_2210_02882/SyntheticProcess.lean) | Algorithms 1–2, Sec. 3.3 Assumptions 1–6 | `dpsgdMasterFieldSeq`, `dpsgdMasterSeq`, `dpsgdWorkerWrite`, `dpsgdWorkerRead`, `dpsgdStepIdx`, `Assumption1Smooth` .. `Assumption6SamplesIndepUniform` |
| [`LocalReadBound.lean`](Papers/arxiv_2210_02882/LocalReadBound.lean) | Sec. 6 Lemma 1 (Eqs. (14)–(15)) and local-read bounds | `norm_localReadSeq_sub_le`, `measurable_dpsgdMasterSeq`, `condExp_fin_indep_uniform`, `condExp_martingale_diff_eq_zero`, `condExp_meanGradNormSq_le`, `integral_meanGradNormSq_le` |
| [`MartingaleBounds.lean`](Papers/arxiv_2210_02882/MartingaleBounds.lean) | Sec. 6 proof of Theorem 1 (Eq. (16) and martingale noise/drift bounds) | `integral_sum_Ico_norm_sq_of_martingaleDiff`, `dpsgdNoiseSum`, `dpsgdDriftSum`, `condExp_dpsgdNoiseSum_eq_zero`, `integral_dpsgdNoiseSum_norm_sq_le_var_add`, `integral_staleNoiseSum_norm_sq_le` |
| [`Convergence.lean`](Papers/arxiv_2210_02882/Convergence.lean) | Sec. 3.3 Theorem 1 (Eqs. (7)–(8)), Sec. 6 proof of Theorem 1 | `dpsgd_one_step_descent`, `dpsgd_weighted_grad_sum_bound`, `dpsgd_ergodic_grad_bound`, `dpsgd_ergodic_grad_bound_var_add` |
| [`ConvergenceRate.lean`](Papers/arxiv_2210_02882/ConvergenceRate.lean) | Sec. 3.3 Corollary 1 (Eqs. (9)–(11)), Sec. 6 proof of Corollary 1 | `dpsgdEqualLrConst`, `dpsgdBalancedLrConst`, `dpsgd_ergodic_rate_equal_lr`, `dpsgd_ergodic_rate_equal_lr_of_one_le`, `dpsgd_ergodic_rate_balanced_lr`, `dpsgd_ergodic_rate_balanced_lr_var_add` |
| [`ScalingAnalysis.lean`](Papers/arxiv_2210_02882/ScalingAnalysis.lean) | Sec. 3.4, Sec. 4.1 Eq. (13) | `dpsgd_async_distributed_specialization`, `dpsgd_lockfree_parallel_specialization`, `worker_delay_sqrt_bound`, `thread_delay_fourth_root_bound`, `minibatch_grad_variance_le`, `dpsgd_minibatch_variance_rate`, `lr_scaling_eq_exp1`, `exists_dpsgd_intended_domain_witness` |
| [`VariationalInference.lean`](Papers/arxiv_2210_02882/VariationalInference.lean) | Sec. 7 (DPSVI: exponential families, ELBO, natural gradients, and DPSVI algorithms) | `expFamMeasure`, `variationalElbo_eq_log_sub_klDiv`, `meanFieldGlobalElbo_optimal_sub_eq_klDiv`, `naturalGrad_meanFieldGlobalElbo`, `dpsviBatchStochGrad_unbiased`, `localWriteFieldSeq_dpsvi_succ`, `dpsgdMasterFieldSeq_dpsvi_succ_sub`, `dpsgdMasterFieldSeq_dpsvi_constStat_eq_dpsgdMasterSeq`, `exists_dpsvi_expFam_witness` |
| [`ActorCritic.lean`](Papers/arxiv_2210_02882/ActorCritic.lean) | Sec. 8.1 (discounted returns, policy gradient theorem, actor-critic gradients, and A2C/HSA2C algorithms) | `discountedReturn`, `backwardReturnFold`, `policyMeasure`, `integral_score_eq_zero`, `gradient_stateValue_policyMeasure`, `gradient_stateWeightedValue_policyMeasure`, `gradient_stateValue_policyMeasure_count`, `policyGrad_advantage_eq_q`, `actorCriticGradPair`, `actorCriticGradPair_fst_advantage_eq_gradient_stateValue`, `gradient_criticSqError` |
| [`ActorCriticProcess.lean`](Papers/arxiv_2210_02882/ActorCriticProcess.lean) | Sec. 3.4 (communication-time analysis), Sec. 8.2, HSA2C master/worker algorithms | `acPack`, `acSplit`, `acBlockMatrix`, `hsa2cUpdateField`, `hsa2cMasterStep_eq_dpsgdMasterFieldSeq`, `hsa2cMasterStep_coupledField_sub`, `total_comm_time_bounds`, `dist_total_time_bounds`, `dist_total_time_bounds_inhabited`, `comm_bottleneck_lt_dtt`, `multistep_comm_time_reduction`, `softmax_fin2_advantage_policyGrad_witness`, `hsa2c_softmax_linear_critic_coupled_witness` |
| [`ErrataWitnesses.lean`](Papers/arxiv_2210_02882/ErrataWitnesses.lean) | Counterexamples to Sec. 3.3–3.4 and Sec. 6 literal claims | 10 genuine-carrier counterexamples (`errata_lemma1_*`, `errata_thm1_*`, `errata_cor1_*`, `errata_sec34_*`) |

## Notation Disambiguations

The following minor typographical slips in `DPSGD_main.tex` are resolved directly by surrounding context in the paper and formalized consistently:

- **Eq. (5) (Section 3.2, line 269)**: The informal single-worker read display omits the step-size factor $-\eta$ in front of the sum, which is present immediately below in Eq. (6) (line 274). `localReadSeq` follows Eq. (6).
- **Line 310 (Assumption 4)**: The inline variance equation writes $V^2 - \|\nabla f(\boldsymbol x)\|$ without the square exponent on $\|\nabla f(\boldsymbol x)\|$; `empirical_grad_variance_eq` proves the exact identity $q(x) - \|\nabla f(x)\|^2 \le V^2$.
- **Section 7 ELBO definition (line 739)**: The entropy term $-E_q[\log p(\boldsymbol z\boldsymbol\beta)]$ is a typographical slip for $-E_q[\log q(\boldsymbol z, \boldsymbol\beta)]$, matching the expanded ELBO expression at line 747 and standard ELBO definitions (`variationalElbo`).
- **Section 7 DPSVI-Worker algorithm (step 10, line 818)**: The worker update writes $+\eta g_i$, which stands for $-\eta g_i$ under the definition $g_i(\boldsymbol\lambda) = -(\hat{\boldsymbol\lambda}_i - \boldsymbol\lambda)$ (line 790) so that DPSVI reduces directly to Algorithm 2 step 8 (`localWriteFieldSeq_dpsvi_succ`, `dpsgdMasterFieldSeq_dpsvi_succ_sub`).
