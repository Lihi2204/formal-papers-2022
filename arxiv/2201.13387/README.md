# L-SVRG and L-Katyusha with Adaptive Sampling (`arXiv:2201.13387v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Boxin Zhao, Boxiang Lyu, and Mladen Kolar, *L-SVRG and L-Katyusha with Adaptive Sampling* (`arXiv:2201.13387v3`).

## Formalization Notes

All references below are anchored to the staged `arXiv:2201.13387v3` manuscript (`00main.tex`, `02aslsvrg.tex`, `03convganalysis.tex`) of *L-SVRG and L-Katyusha with Adaptive Sampling* (Boxin Zhao, Boxiang Lyu, Mladen Kolar). Each mathematical discrepancy identified between printed displays and their underlying derivations is paired with both a repaired Lean 4 formulation proved under standard Lean axioms and a compiling counterexample on genuine canonical carriers.

### 1. Algorithm 5 (OSMD Solver): Exponent Factor and Sorting-Rank Test

#### 1a. Unnormalized update exponent (Algorithm 5, Line 3; Section 2, `02aslsvrg.tex`)

Line 3 of Algorithm 5 (OSMD Solver) defines
$$\tilde{p}^{t+1}_{i_t} = p^t_{i_t} \exp\!\left(\frac{\zeta_t a^t_{i_t}}{(p^t_{i_t})^3}\right)$$
when called from Line 11 of Algorithm 4 (AdaOSMD sampler) with $\zeta_t = \eta_h$ for expert index $h \in [H]$. Comparing with the exact sampling-loss gradient estimator in Section 2 (`02aslsvrg.tex`),
$$\left[\nabla \hat{V}^t_e(\mathbf{p}^t_h; \mathbf{p}^t)\right]_{i_t} = -\frac{1}{n^2}\cdot \frac{a^t_{i_t}}{p^t_{i_t}(p^t_{h,i_t})^2},$$
the printed Line 3 omits the $1/n^2$ factor (unless absorbed into $\zeta_t = \eta_h/n^2$) and replaces $p^t_{i_t} (p^t_{h,i_t})^2$ by $(p^t_{i_t})^3$.

- **Counterexample (`AdaOSMD.lean`)**: `exists_alg4_exp_typo_not_isMinOn_mirrorDescentObj` exhibits concrete parameters ($n = 2$, $\alpha = 1/2$, $p = p_h = (1/2, 1/2)$, $i_t = 0$, $a_0 = 1$, $\eta = 1/12$) where projecting the literal formula `alg4LiteralUnnormUpdate` onto `truncatedSimplex 2 (1/2)` fails to minimize `mirrorDescentObj`.
- **Repair (`AdaOSMD.lean`)**: `osmdUnnormUpdate` uses the exact exponent $\eta_h a^t_{i_t} / (n^2 p^t_{i_t} (p^t_{h,i_t})^2)$, and `isMinOn_cappingSimplexSolver_mirrorDescentObj` / `eq_cappingSimplexSolver_of_isMinOn_mirrorDescentObj` establish existence and uniqueness of the mirror-descent minimizer.

#### 1b. Sorting-permutation index in the capping threshold (Algorithm 5, Line 8; Section 2, `02aslsvrg.tex`)

After sorting $\tilde{p}^{t+1}_{\pi(1)} \le \tilde{p}^{t+1}_{\pi(2)} \le \dots \le \tilde{p}^{t+1}_{\pi(n)}$, Line 8 of Algorithm 5 sets $p^{t+1}_i = \alpha / n$ if $\pi(i) < i^t_\star$ and scales $\tilde{p}^{t+1}_i$ otherwise. The KKT condition for the entropic projection clamps the $i^t_\star - 1$ *smallest* sorted coordinates, i.e., indices satisfying $\pi^{-1}(i) < i^t_\star$ (equivalently $p^{t+1}_{\pi(k)} = \alpha/n$ for $k < i^t_\star$), rather than testing the forward image $\pi(i) < i^t_\star$. On `Fin 2`, every permutation is an involution (`alg4LiteralCapping_eq_cappingSimplexSolver_fin_two`), so $n = 3$ is the minimal dimension where the two tests diverge.

- **Counterexample (`AdaOSMD.lean`)**: `exists_alg4_pi_typo_not_mem_truncatedSimplex` constructs `tildeP = ![11, 1, 10]` on `Fin 3` with $\alpha = 1/2$ and its unique sorting permutation $\pi = (\cdot + 1)$, showing `alg4LiteralCapping (1/2) tildeP π 1 = 5/126 < 1/6 = α/n`, which exits `truncatedSimplex 3 (1/2)`.
- **Repair (`AdaOSMD.lean`)**: `cappingSimplexSolver` checks `(π.symm i).1 < rStar` and is proved in `cappingSimplexSolver_mem_truncatedSimplex` and `isMinOn_cappingSimplexSolver_entropicBregman` to be the unique entropic Bregman projection onto `truncatedSimplex n α`.

### 2. Theorem 1: Variance Summation Index Shift

Theorem 1 (Section 3, `03convganalysis.tex`) and the conclusion of its proof (Appendix A.1, `00main.tex`) print the cumulative variance term as
$$\eta^2 \sum_{t=0}^T \alpha_1^{T-t} \mathbb{E}\!\left[V_e^t(\mathbf{p}^t) - V_e^t(\mathbf{p}^{\mathrm{IS}})\right].$$
Unrolling the one-step conditional inequality in Appendix A.1 from $t = T - 1$ down to $t = 0$ actually yields $T$ terms indexed $t = 0, \dots, T - 1$ with exponents $\alpha_1^{T - 1 - t}$ (matching the analogous expression in Theorem 3, Section 3):
$$\eta^2 \sum_{t=0}^{T-1} \alpha_1^{T - 1 - t} \mathbb{E}\!\left[V_e^t(\mathbf{p}^t) - V_e^t(\mathbf{p}^{\mathrm{IS}})\right].$$
Since $V_e^t(\mathbf{p}^t) - V_e^t(\mathbf{p}^{\mathrm{IS}})$ can be strictly negative at the final step and every earlier term is missing a factor $\alpha_1^{-1}$, the printed sum can strictly underestimate $\mathbb{E}[\|x^T - x^\star\|^2 + \frac{4\eta^2\bar{L}}{\rho}\mathcal{D}^T]$.

- **Counterexample (`LSVRGCounterexamples.lean`)**: `exists_thm1_printed_index_counterexample` constructs a two-component strongly convex problem on `ℝ` ($n = 2$, $T = 2$, $\eta = 1/7$, $\rho = 1$, $x^0 = w^0 = 1$, $x^\star = 0$, $p^t \in \mathcal{A}$ with $\alpha = 10^{-4}$) satisfying all standing hypotheses and Algorithm 1 initialization for which the printed right-hand side is strictly smaller than the left-hand side at $T = 2$.
- **Repair (`LSVRG.lean`)**: `asLsvrg_strongConvex_convergence` (and its `AdaOSMD` and $\epsilon$-accuracy corollaries) proves the unrolled bound with $\sum_{t=0}^{T-1} \alpha_1^{T - 1 - t} \mathbb{E}[V_e^t(\mathbf{p}^t) - V_e^t(\mathbf{p}^{\mathrm{IS}})]$.

### 3. Theorem 2: Step-Size Condition and Lyapunov Coefficient

#### 3a. Step-size condition $\eta \le 1 / (6 L_F)$ vs. $\eta \le 1 / (6 \bar{L})$ (Section 3, `03convganalysis.tex`, and Appendix A.2, `00main.tex`)

Theorem 2 states $\eta \le 1 / (6 L_F)$. In the proof (Appendix A.2, `00main.tex`), setting $\beta = \frac{6}{5}\eta$ requires two inequalities:
1. $1/\eta - L_F - 1/\beta = \frac{1}{6\eta} - L_F \ge 0$, which holds under $\eta \le 1 / (6 L_F)$ (note also the sign reversal printed as $\frac{1}{6\eta} - L_F \le 0$ in Appendix A.2);
2. $\frac{24}{5}\eta \bar{L} \le \frac{4}{5}$ to pass between the subsequent aligned inequalities in Appendix A.2, which requires $\eta \le 1 / (6 \bar{L})$.

Whenever $L_F < \bar{L}$, the step-size range $\eta \in (1/(6\bar{L}), 1/(6 L_F)]$ satisfies the printed hypothesis yet violates $\eta \le 1/(6\bar{L})$ and can break the convergence bound.

- **Counterexample (`LSVRGCounterexamples.lean`)**: `exists_thm2_printed_stepsize_counterexample` constructs a smooth convex problem on `EuclideanSpace ℝ (Fin 90000)` with $L_i = 90000$, $\bar{L} = 90000$, $L_F = 1$, $\eta = 1/6 = 1/(6 L_F)$, $\rho = 1$, $x^0 = w^0 = e_0$, $\mathbf{p}^t \equiv \mathbf{p}^{\mathrm{IS}}$, and $T = 2$ satisfying every printed assumption of Theorem 2 while $\mathbb{E}[F(\hat{x}^2) - F(x^\star)] > 17/2$ strictly exceeds the printed upper bound.
- **Repair (`LSVRGWeak.lean`)**: `asLsvrg_weakConvex_convergence_uninit` and `asLsvrg_weakConvex_convergence` replace $\eta \le 1 / (6 L_F)$ with $\eta \le 1 / (6 \bar{L})$.

#### 3b. Spurious $(1 - \rho)$ factor in $\Xi^t$ (Appendix A.2, `00main.tex`)

In the intermediate bound of Appendix A.2 (`00main.tex`), the control-variate term on the right-hand side is $-\beta \bar{L} \mathcal{D}^t$ (evaluated at step $t$). When adding Lemma 4 (Appendix B) scaled by $\alpha = \frac{\beta \bar{L}}{\rho} = \frac{6\eta \bar{L}}{5\rho}$, combining the $\mathcal{D}^t$ terms gives $(\alpha(1-\rho) + \beta\bar{L})\mathcal{D}^t = \alpha\mathcal{D}^t$ on the left and $\alpha\mathbb{E}_t[\mathcal{D}^{t+1}]$ on the right. Instead, the subsequent display in Appendix A.2 moves $-\beta\bar{L}$ onto $\mathbb{E}_t[\mathcal{D}^{t+1}]$, writing $\frac{6\eta\bar{L}(1-\rho)}{5\rho}$ on both $\mathcal{D}^t$ and $\mathbb{E}_t[\mathcal{D}^{t+1}]$ and defining $\Xi^t$ at the start of Appendix A.2 with that spurious $(1 - \rho)$ factor.

- **Counterexample (`LSVRGCounterexamples.lean`)**: `exists_thm2_printed_lyapunov_counterexample` proves both that (1) even under Algorithm 1 initialization $x^0 = w^0$ and the repaired step size $\eta = 1/(6\bar{L})$, the printed conditional descent inequality in Appendix A.2 for `asLsvrgWeakLyapunovPrinted` fails on a positive-measure cylinder at $t = 12$; and (2) without $x^0 = w^0$, the printed final bound fails at $T = 1$, $\rho = 1$, and $\eta = 1/(6\bar{L})$.
- **Repair (`LSVRGWeak.lean`)**: Omitting $(1 - \rho)$ in `asLsvrgWeakLyapunov` restores conditional one-step descent (`condExp_asLsvrgWeakLyapunov_step_le`) and the uninitialized convergence theorem (`asLsvrg_weakConvex_convergence_uninit`). Furthermore, under Algorithm 1 initialization $x^0 = w^0$ and $\eta \le 1/(6\bar{L})$, exploiting the zero-variance deterministic initial step $t = 0$ recovers the exact printed $(1 - \rho)$ factor in the final bound (`asLsvrg_weakConvex_convergence`).

### 4. Minor Typographical and Totalization Notes

- **Missing `\nabla` symbols**: Algorithm 2 Line 6 (`02aslsvrg.tex`) writes $\nabla f_{i_t}(x^t) - f_{i_t}(w^t)$ and $+ F(w^t)$ in place of $\nabla f_{i_t}(w^t)$ and $+\nabla F(w^t)$; similarly, intermediate displays in the proofs of Theorem 3 (Appendix A.3, `00main.tex`) and Lemma 3 (Appendix B, `00main.tex`) omit `\nabla` on $f_i(w^t)$ (while using the full gradients immediately afterward).
- **Repeated variance term in Theorem 3 proof (Appendix A.3, `00main.tex`)**: One aligned intermediate display in Appendix A.3 prints $+\frac{\theta_2}{2\bar{L}\theta_1}\{V_e^t(\mathbf{p}^t) - V_e^t(\mathbf{p}^{\mathrm{IS}})\}$ twice before returning to the single copy on the next line; the theorem statement itself (Section 3, `03convganalysis.tex`) is exact.
- **Minor display typos in Theorem 2 proof (Appendix A.2, `00main.tex`)**: The telescoping sum in Appendix A.2 prints $-\Xi^0$ inside the sum instead of $-\Xi^t$, and the final $\Xi^0$ bound prints $x^t - x^\star$ inside the gradient inner product instead of $w^0 - x^\star$.
- **Intermediate form in Lemma 3 (Appendix B, `00main.tex`)**: The proof body derives the control-variate form bounded by $4\bar{L}(F(x^t)-F(x^\star)) + 2\bar{L}\mathcal{D}^t$ (`condExp_norm_asLsvrgIterGrad_sub_sq_le_controlVariate`), which implies the stated suboptimality form bounded by $4\bar{L}(F(x^t)-F(x^\star)) + 4\bar{L}(F(w^t)-F(x^\star))$ via $\mathcal{D}^t \le 2(F(w^t) - F(x^\star))$ (`condExp_norm_asLsvrgIterGrad_sub_sq_le`); both statements hold unconditionally.
- **Degenerate denominator in Equation (3) (Section 2, `02aslsvrg.tex`)**: When $\nabla f_j(x^t) = \nabla f_j(w^t)$ for all $j$ (e.g., at $x^0 = w^0$), the denominator in Equation (3) vanishes; `oracleSamplingDist` (`Defs.lean`) totalizes this case to the uniform distribution while matching Equation (3) whenever any difference is nonzero.

## Source & Attribution

- **Title**: *L-SVRG and L-Katyusha with Adaptive Sampling*
- **Author(s)**: Boxin Zhao, Boxiang Lyu, Mladen Kolar
- **Copyright**: Copyright © 2022 Boxin Zhao, Boxiang Lyu, Mladen Kolar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.13387 (`arXiv:2201.13387v3`); arXiv cs.LG (2022; updated 2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, theorem, lemma, algorithm analysis, non-vacuity witness, and counterexample in this formalization is proved in Lean 4 strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms. All declarations in `Papers/arxiv_2201_13387/` live inside `namespace Papers.arxiv_2201_13387` and are built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers over a real inner product space `E` (`NormedAddCommGroup E` and `InnerProductSpace ℝ E`), plus concrete `EuclideanSpace ℝ (Fin d)` and `ℝ` realizations.

Mathematical discrepancies discovered between statements and proofs in `arXiv:2201.13387v3` (in Algorithm 5 and Theorems 1 and 2) are amended in the main convergence and optimality theorems (`AdaOSMD.lean`, `LSVRG.lean`, and `LSVRGWeak.lean`), while the literal printed variants are disproved via compiling counterexamples in `AdaOSMD.lean` and `LSVRGCounterexamples.lean`. Full details and section-level source citations appear in `## Formalization Notes`.

**Non-theorem empirical boundary:** Sections 4 and 5 of `arXiv:2201.13387v3` (Synthetic data experiment and Real data experiment, including Figures 1–6) report synthetic Monte Carlo simulations and numerical experiments on the `w8a` LibSVM dataset rather than formal mathematical theorems. The underlying structural phenomenon illustrated in Section 3.3 and Section 4.3 — simultaneous smoothness heterogeneity, optimization heterogeneity, global smoothness strictly below average smoothness ($L_F < \bar{L}$), and strict dynamic-vs-importance variance reduction ($V_e(\mathbf{p}_\star) < V_e(\mathbf{p}^{\mathrm{IS}})$) under concept shift — is formally verified on `EuclideanSpace ℝ (Fin 2)` in `exists_euclidean_joint_adaptive_sampling_witness` (`LKatyusha.lean`).

## Module Map

| File | Role |
|:--- |:--- |
| `Papers/arxiv_2201_13387.lean` | Root export module importing all seven paper submodules |
| `Papers/arxiv_2201_13387/Defs.lean` | Finite-sum problem setup, $\bar{L}$, $L_{\max}$, $\sigma_\star^2$, effective/ordinary sampling variance, $\mathbf{p}^{\mathrm{IS}}$, $\mathbf{p}_\star$, deterministic step maps, and Lemmas 1, 2, 5, 6 |
| `Papers/arxiv_2201_13387/AdaOSMD.lean` | Truncated simplex $\mathcal{A}$, unnormalized negative entropy $D_{\Phi_e}$, sampling loss estimators, `AdaOSMD` trajectory, KKT optimality/uniqueness for `cappingSimplexSolver`, and Algorithm 5 counterexamples |
| `Papers/arxiv_2201_13387/StochasticProcess.lean` | Filtered probability space on `ℕ → Fin n × Bool`, adapted AS-LSVRG and AS-LKatyusha processes, unbiasedness, conditional variance identities, Lemmas 3 and 4, and coupled `AdaOSMD` policies |
| `Papers/arxiv_2201_13387/LSVRG.lean` | Strongly convex AS-LSVRG convergence (Theorem 1), `AdaOSMD` and $\mathbf{p}^{\mathrm{IS}}$ specializations, and $\epsilon$-accuracy complexity |
| `Papers/arxiv_2201_13387/LSVRGWeak.lean` | Weakly convex AS-LSVRG ergodic convergence (Theorem 2, both uninitialized and $x^0 = w^0$) and `AdaOSMD` specialization |
| `Papers/arxiv_2201_13387/LKatyusha.lean` | Strongly convex AS-LKatyusha convergence (Theorem 3), `AdaOSMD` and $\mathbf{p}^{\mathrm{IS}}$ specializations, accelerated spectral-gap complexity, and 2D Euclidean joint witness |
| `Papers/arxiv_2201_13387/LSVRGCounterexamples.lean` | Compiling counterexamples to the printed variance index shift in Theorem 1 and the printed step-size / Lyapunov $(1-\rho)$ factor in Theorem 2 |
| `## Formalization Notes` | Statement and typographical notes relative to `arXiv:2201.13387v3` |

## Source-to-Lean Correspondence (`arXiv:2201.13387v3`)

- **Problem Setup & Quantities (Sections 2–3)**:
  - Finite-sum problem (Equation (1), Section 1): `TauCeti.finiteSumObj`, `TauCeti.finiteSumGrad`.
  - Smoothness and heterogeneity (Assumptions 1–3, Section 3): `ConvexOn ℝ Set.univ`, `TauCeti.HasLipschitzGrad`, `StrongConvexOn Set.univ μ`, `avgSmoothness`, `maxSmoothness`, `smoothnessHeterogeneity`, `optHeterogeneity`.
  - Sampling variance & distributions (Equations (2)–(3), Section 2; Section 3): `effSamplingVar`, `samplingVar`, `importanceSamplingDist`, `oracleSamplingDist`, `effSamplingVar_oracleSamplingDist_le`, `effSamplingVar_oracleSamplingDist_le_importanceSamplingDist`, `controlVariateDist`.
- **Algorithms (Algorithms 1–2, 4–5; Section 2)**:
  - AS-LSVRG (Algorithm 1) & AS-LKatyusha (Algorithm 2) operators and adapted trajectories: `asLsvrgGradEst`, `asLsvrgXStep`, `coinFlipUpdate`, `asLsvrgIterX`, `asLsvrgIterW`, `asLsvrgIterGrad`, `asLkatyushaInterp`, `asLkatyushaZStep`, `asLkatyushaVStep`, `asLkatyushaIterZ`, `asLkatyushaIterV`, `asLkatyushaIterW`, `asLkatyushaIterX`, `asLkatyushaIterGrad`.
  - AdaOSMD sampler (Algorithm 4, Line 11) & OSMD Solver (Algorithm 5): `truncatedSimplex`, `unnormNegEntropy`, `entropicBregman`, `adaOsmdInitGradBound`, `adaOsmdNumExperts`, `adaOsmdExpertRate`, `adaOsmdMetaRate`, `adaOsmdInitWeight`, `samplingLoss`, `samplingLossEst`, `samplingLossGradEst`, `osmdUnnormUpdate`, `cappingSimplexSolver`, `adaOsmdStep`, `adaOsmdTrajectory`, `asLsvrgAdaOsmdPolicy`, `asLkatyushaAdaOsmdPolicy`, plus KKT projection optimality (`isMinOn_cappingSimplexSolver_entropicBregman`, `isMinOn_cappingSimplexSolver_mirrorDescentObj`, `eq_cappingSimplexSolver_of_isMinOn_mirrorDescentObj`).
- **Technical Lemmas (Appendix B)**:
  - Lemma 1: `hasLipschitzGrad_finiteSumObj_avgSmoothness`, `convexOn_and_hasLipschitzGrad_finiteSumObj`.
  - Lemma 2: `bregman_nonneg_and_le_half_mul_norm_sq`, `norm_grad_sub_sq_le_two_mul_bregman`, `norm_grad_sub_sq_div_two_mul_le_bregman`, `convex_smooth_bregman_bounds`.
  - Lemma 3: `condExp_norm_asLsvrgIterGrad_sub_sq`, `condExp_norm_asLsvrgIterGrad_sub_sq_le_controlVariate`, `condExp_norm_asLsvrgIterGrad_sub_sq_le`.
  - Lemma 4: `condExp_asLsvrg_controlVariateDist_succ_le`.
  - Lemma 5: `katyushaZPotential_step_le`, `katyushaZPotential_avgSmoothness_step_le`.
  - Lemma 6: `asLkatyushaVStep_sub_le`, `finiteSumObj_asLkatyushaVStep_le`, `finiteSumObj_asLkatyushaVStep_le_of_eta_eq`.
- **Main Theorems (Section 3 & Appendix A)**:
  - Theorem 1: `asLsvrgStrongLyapunov`, `condExp_asLsvrgStrongLyapunov_succ_le`, `asLsvrg_strongConvex_convergence`, `asLsvrgAdaOsmd_strongConvex_convergence`, `asLsvrg_importanceSampling_strongConvex_convergence`, `asLsvrg_strongConvex_eps_accuracy_of_pow_le`, `asLsvrg_strongConvex_eps_accuracy`.
  - Theorem 2: `asLsvrgWeakLyapunov`, `condExp_asLsvrgWeakLyapunov_step_le`, `asLsvrg_weakConvex_convergence_uninit`, `asLsvrg_weakConvex_convergence`, `asLsvrgAdaOsmd_weakConvex_convergence`.
  - Theorem 3: `katyushaLyapunov`, `condExp_katyushaLyapunov_succ_le`, `asLkatyusha_strongConvex_convergence`, `asLkatyusha_strongConvex_convergence_init`, `asLkatyushaAdaOsmd_strongConvex_convergence`, `asLkatyusha_importanceSampling_strongConvex_convergence`, `asLkatyusha_accelerated_rate_bound`.
  - Benefits of adaptive sampling (Section 3.3): `cumVarianceBenefit`, `cumVarianceBenefit_oracle_nonneg`, `exists_heterogeneous_adaptive_sampling_witness`, `exists_euclidean_joint_adaptive_sampling_witness`.

## Verification

```bash
lake build
lake exe axioms --module Papers.arxiv_2201_13387
```
