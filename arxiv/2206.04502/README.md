# Formalization of *What is a Good Metric to Study Generalization of Minimax Learners?* (`arXiv:2206.04502v1`)

## Source & Attribution

- **Title**: *What is a Good Metric to Study Generalization of Minimax Learners?*
- **Author(s)**: Asuman Ozdaglar, Sarath Pattathil, Jiawei Zhang, Kaiqing Zhang
- **Copyright**: Copyright © 2022 Asuman Ozdaglar, Sarath Pattathil, Jiawei Zhang, Kaiqing Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.04502 (`arXiv:2206.04502v1`); arXiv stat.ML (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete Lean 4 formalization of the mathematical definitions, lemmas, propositions, theorems, algorithms, and analytical examples in the compiled TeX source of `arXiv:2206.04502v1` (`Min_Max_Generalization.tex`, `Introduction.tex`, `Preliminary.tex`, `Metric.tex`, `Comparison_GDA_GDMax.tex`, `Conclusion.tex`, and `Appendix.tex`, excluding the uncompiled stub `Experiment.tex` and the empirical MNIST GAN image/norm plots in `Appendix.tex` Appendix D.5).

All declarations live strictly inside `namespace Papers.arxiv_2206_04502` and are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms. Where the compiled preprint contains minor typographical slips or omitted side conditions (for example, missing discrete Gronwall exponential factors `exp(c₀ ℓ)`, missing factor-of-`2` constants, `m ≥ 2n` column-rank arithmetic, symmetric truncation vs. one-sided truncation, and `-θ²/(2n)` vs. `-θ²/(2n²)` scaling), both the repaired formal theorems and explicit counterexample witnesses against the literal statements are proved; see [Formalization Notes](#formalization-notes).

## Module Map

| Module | Source Coverage (`arXiv:2206.04502v1`) | Main Contents |
| :--- | :--- | :--- |
| [Defs.lean](Papers/arxiv_2206_04502/Defs.lean) | Sec. 2, Sec. 3, App. D (`Preliminary.tex`, `Metric.tex`, `Appendix.tex`) | Empirical/population risks (`empRisk`, `popRisk`), primal risk & primal gap (`primalPopRisk`, `popPrimalGap`, `genErrPrimalRisk`, `genErrPrimalGap`), primal-dual risk (`popPrimalDualRisk`, `genErrPrimalDual`), stability (`IsStableAlg`), capacities (`popThetaCapacity`, `empThetaCapacity`, `popWCapacity`, `empWCapacity`), `negSwapObj`, and exact decompositions |
| [ProjectedAscent.lean](Papers/arxiv_2206_04502/ProjectedAscent.lean) | Sec. 3.2, App. C.1–C.2, App. D.4 | `projAscentStep`, `projAscentIter`, convex-projection non-expansiveness, Fejér monotonicity, `O(1/(γ s))` smooth concave convergence, gradient perturbation bounds, and `chooseAscentSteps` |
| [Stability.lean](Papers/arxiv_2206_04502/Stability.lean) | Sec. 2, Sec. 3.1, App. A | Minimization excess-risk decomposition, Hardt–Recht–Singer stability (`thm_hardt`), max–expectation interchangeability (`thm_exc`, `remark_interchange`), adversarial training (`adv_interchange`, `adv_genErrPrimalRisk_le`), and Farnia–Ozdaglar strongly concave bounds (`farnia_stronglyConcave_bound`) |
| [AnalyticalExample.lean](Papers/arxiv_2206_04502/AnalyticalExample.lean) | Sec. 3.1 (`example:main_ex`), Sec. 3.3, App. B | Symmetrically truncated Gaussian law (`truncGaussMeasure`), exact risk/capacity calculations (`genErrPrimalRisk_exRisk_nonpos`), concentration bounds (`lemma_interval`), and constant primal-gap lower bounds (`example_pop_risk_gap_ge`, `example_min_gap_ge`) |
| [GanExample.lean](Papers/arxiv_2206_04502/GanExample.lean) | Sec. 3.1 (`example:gan`), Sec. 4.3 (`capacity_gan`), App. D.4 | GAN minimax risk separation (`example_gan_min_gap_ge`), linear-discriminator population optimality (`gan_pop_opt_linear_discr`), and `Ω(√n)` empirical capacity lower bound (`lemma_capacity_gan`, `capacity_gan_empMaxSet_norm_ge`) |
| [PrimalGapBounds.lean](Papers/arxiv_2206_04502/PrimalGapBounds.lean) | Sec. 3.2, App. C.1–C.2, App. D.1 | Nonconvex–concave primal-risk (`lemma_main1`), Lemma 13 (`virtual2`, `tildeoriginal`, `not_virtual2_stable_sq`), primal-min error (`lemma_min_gap`), primal-gap (`thm_main3`), and convex–concave primal-dual (`thm_pd_cc`) generalization bounds |
| [NonconvexNonconcave.lean](Papers/arxiv_2206_04502/NonconvexNonconcave.lean) | Sec. 3.4, App. C.3–C.4 | Inner-maximization oracle classes (`IsPopMaxOracle*`, `IsEmpMaxOracle*`), gradient-ascent sufficient conditions (`sufficient_diminishing_pop`, `sufficient_const_pop`, `sufficient_diminishing_emp`, `sufficient_const_emp`), and nonconvex–nonconcave generalization bounds (`lemma_ncncp`, `thm_ncncpg`) |
| [ProximalPoint.lean](Papers/arxiv_2206_04502/ProximalPoint.lean) | App. D.2–D.3 | Proximal point algorithm (`IsPPAIter`, `ppaIter`, `ppaAvgIter`), stability (`lemma_ppa_stab`), primal-dual generalization (`thm_ppa_gen`), ergodic convergence (`lemma_ppa_rate`), and population PD risk (`thm_ppa_pop_pd_risk`) |
| [GdaVsGdmax.lean](Papers/arxiv_2206_04502/GdaVsGdmax.lean) | Sec. 4.1–4.2, App. D.4 (`alg_gda`, `alg_gdmax`) | GDA/GDMax (`gdaIter`, `gdaDiminishingIter`, `IsGDMaxIter`), empirical convergence rate (`HasEmpiricalConvRate`), `populated_primal_gap`, GDA stability (`lemma_gda_stab`), GDA primal risk (`prop_primal_risk_GDA`), iterate boundedness (`lemma_gda_bounded`), and sharpness witnesses |
| [GdaVsGdmaxExamples.lean](Papers/arxiv_2206_04502/GdaVsGdmaxExamples.lean) | Sec. 4.1 (`example2`), Sec. 4.2 | Quadratic counterexample contrasting `-θ²/(2n)` (`ex2_literal_genErr_eq`) vs. `-θ²/(2n²)` (`ex2_repaired_genErr_eq`) and GDA vs. GDMax on `example:main_ex` (`gdaStep_exRisk_one_step`, `gdmax_exRisk_pop_risk_gap_ge`) |

## Build and Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2206_04502'
lake exe axioms --module 'Papers.arxiv_2206_04502'
```

## Formalization Notes

All entries below document mathematical discrepancies or omitted side conditions observed in the compiled TeX source of Ozdaglar, Pattathil, Zhang, and Zhang, *What is a Good Metric to Study Generalization of Minimax Learners?* (`arXiv:2206.04502v1`). Where a literal statement admits a counterexample under all standing hypotheses of the paper, a formal counterexample theorem is proved alongside the repaired formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Adversarial Training Indicator Sign (`Preliminary.tex:159`, Example 1)

- **Compiled text**: Defines the indicator $\iota_B(v) = 0$ for $v \in B$ and $\iota_B(v) = +\infty$ otherwise inside the maximization objective $f(w, \theta; z) = g(w; \theta_z) + \iota_{B(z, \epsilon_0)}(\theta_z)$.
- **Discrepancy**: Because the inner problem maximizes over $\theta$, setting $\iota_B(v) = +\infty$ outside $B(z, \epsilon_0)$ forces $\sup_\theta (g(w; \theta_z) + \iota_{B(z, \epsilon_0)}(\theta_z)) = +\infty$ whenever $B(z, \epsilon_0) \ne \mathrm{univ}$.
- **Counterexample witness**: [`adv_pos_infty_indicator_trivial`](Papers/arxiv_2206_04502/Stability.lean) and [`adv_pos_infty_indicator_trivial_normed`](Papers/arxiv_2206_04502/Stability.lean) in `Stability.lean`.
- **Repaired formalization**: Explicit domain restriction $\theta_z \in \overline{B}(z, \epsilon_0)$ via `advBallDomain` and `advObj` (`adv_interchange`, `adv_genErrPrimalRisk_le`).

### 2. Analytical Example: Truncation, Intervals, Constants, and $L_\theta^*$ (`Metric.tex:22, 204`; `Appendix.tex:78-113`)

1. **One-sided vs. symmetric Gaussian truncation (`Metric.tex:22`, Example 2)**:
   - **Compiled text**: Writes $y \sim N(0, 1/\sqrt{n})$ (standard deviation $1/\sqrt{n}$, variance $1/n$, matching $\sum_{i=1}^n y_i \sim N(0, 1)$ at `Appendix.tex:79`) and defines $z = y$ if $|y| < \lambda \log n / \sqrt{n}$ and $z = \lambda \log n / \sqrt{n}$ if $y \ge \lambda \log n / \sqrt{n}$, omitting both the symmetric lower clamp for $y \le -\lambda \log n / \sqrt{n}$ and $n \ge 2$ (`n = 1` makes $\log n = 0$).
   - **Discrepancy**: Under one-sided truncation $z = \min(y, \lambda \log n / \sqrt{n})$, $\mathbb{E}[z] < 0$, so the population risk formula of Example 2 ($r(w, \theta) = w^2 / 2 - (\theta^2 / (2n^2) + 1)w$) fails for all $w \ne 0, \theta \ne 0$.
   - **Counterexample witness**: [`popRisk_exRisk_asymmTrunc_ne`](Papers/arxiv_2206_04502/AnalyticalExample.lean) in `AnalyticalExample.lean`.
   - **Repaired formalization**: Two-sided symmetric truncation `symTrunc` and `truncGaussMeasure` (`integral_truncGaussMeasure_eq_zero`, `popRisk_exRisk`).

2. **Exact Lipschitz constant $L_\theta^*$ (`Metric.tex:204`)**:
   - **Compiled text**: States $L_\theta^* = \lambda \log n / \sqrt{n}$ for $f(w^*, \cdot; z)$ on $\Theta = [-\lambda n, \lambda n]$ and $4 L_\theta^* C_e / \sqrt{n} = 4 \log n$.
   - **Discrepancy**: Because $\partial_\theta f(1, \theta; z) = -\theta / n^2 + z$, at $\theta = \mp \lambda n$ and $z = \pm \lambda \log n / \sqrt{n}$ the slope reaches $\lambda \log n / \sqrt{n} + \lambda / n > \lambda \log n / \sqrt{n}$, so $f(1, \cdot; z)$ is not $(\lambda \log n / \sqrt{n})$-Lipschitz on $\Theta$, and $4 L_\theta^* C_e / \sqrt{n}$ carries $\lambda^2$.
   - **Counterexample witness**: [`not_lipschitzOn_exRisk_theta_log_div_sqrt`](Papers/arxiv_2206_04502/AnalyticalExample.lean) in `AnalyticalExample.lean`.
   - **Repaired formalization**: [`lipschitzOn_exRisk_theta`](Papers/arxiv_2206_04502/AnalyticalExample.lean) and [`example_empThetaCapacity_and_lipschitz`](Papers/arxiv_2206_04502/AnalyticalExample.lean) with exact $L_\theta^* = \lambda(\log n / \sqrt{n} + 1/n)$.

3. **Intervals and numerical constants (`Appendix.tex:78-113`, Lemma 7 and Proposition 3)**:
   - **Compiled text**: The proof of Lemma 7 alternates between $3 \log n / \sqrt{n}$ (`Appendix.tex:82, 85-88`) and $\lambda \log n / \sqrt{n}$ (`Metric.tex:22`), omits explicit thresholds such as $n \ge 2, \lambda \ge 6$, repeats $[0.5, \lambda]$ for $[2, \lambda]$ (`Appendix.tex:91`), writes $w_S \le 0.9$ (`Appendix.tex:100`; exact value at $0.5$ is $1 - 0.5^2/2 = 0.875$), and writes $0.05$ (`Appendix.tex:109`) where the preceding display in Proposition 3 has $0.005$ (since $0.4 \cdot 0.005 = 0.002 < 0.02$; the $\ge 0.02$ bound of Example 2 comes from $|\sum z_i| \in [2, \lambda]$, where $r(w_S) - r(1) = 1/2$ and the event probability exceeds $0.04$).
   - **Repaired formalization**: [`prob_abs_sum_truncGauss_Icc_half_gt`](Papers/arxiv_2206_04502/AnalyticalExample.lean), [`prob_abs_sum_truncGauss_Icc_two_gt`](Papers/arxiv_2206_04502/AnalyticalExample.lean), [`lemma_interval`](Papers/arxiv_2206_04502/AnalyticalExample.lean), [`exEmpMinimizer_le_of_mem_Icc_half`](Papers/arxiv_2206_04502/AnalyticalExample.lean) ($w_S \le 0.875$), [`example_pop_risk_gap_ge_of_six_le`](Papers/arxiv_2206_04502/AnalyticalExample.lean) ($\ge 0.02$), [`example_min_gap_ge_of_six_le`](Papers/arxiv_2206_04502/AnalyticalExample.lean) ($\ge 0.005$), and [`genErrPrimalGap_exEmpMinimizer_ge_of_six_le`](Papers/arxiv_2206_04502/AnalyticalExample.lean).

### 3. Nonconvex–Concave Gradient-Ascent Stability and Constants (`Appendix.tex:150-289`)

- **Lemma 13 stability exponent (`Appendix.tex:268-270`)**:
  - **Compiled text**: Lemma 13 states that the stability of the virtual algorithm $\tilde{A}(S) = (w^*, \tilde{\theta}_S)$ is $\epsilon_{sta}(\tilde{A}) = 2 s (L_\theta^*)^2 / (n \ell_{\theta\theta})$.
  - **Discrepancy**: Under Definition 3 (`IsStableAlg`), parameter stability of $\tilde{A}$ is linear in $L_\theta^*$, namely $2 s L_\theta^* / (n \ell_{\theta\theta})$ (matching Lemma 12 at `Appendix.tex:241`). Squaring $L_\theta^*$ belongs only in the subsequent Hardt–Recht–Singer generalization bound (`Appendix.tex:273`). For $L_\theta^* = 1/2, \ell_{\theta\theta} = 1, s = n = 1$, $\|\tilde{\theta}_S - \tilde{\theta}_{S'}\| = 1 > 1/2 = 2 s (L_\theta^*)^2 / (n \ell_{\theta\theta})$.
  - **Counterexample witness**: [`not_virtual2_stable_sq`](Papers/arxiv_2206_04502/PrimalGapBounds.lean) in `PrimalGapBounds.lean`.
  - **Repaired formalization**: [`virtual2`](Papers/arxiv_2206_04502/PrimalGapBounds.lean) (stability $2 s L_\theta^* / (n \ell_{\theta\theta})$) and [`tildeoriginal`](Papers/arxiv_2206_04502/PrimalGapBounds.lean) (generalization bound $2 s (L_\theta^*)^2 / (n \ell_{\theta\theta})$).
- **Proof-step constants and projection initialization (`Appendix.tex:150-259`)**:
  - `Appendix.tex:150, 235` initialize projected gradient ascent at $0$ without noting $P_\Theta(0)$ when $0 \notin \Theta$; `Appendix.tex:157, 242` write $\ell_{\theta\theta} C^2 / s$ (the smooth concave rate has factor $1/2$, i.e. $\ell_{\theta\theta} C^2 / (2 s)$); `Appendix.tex:250-251` omit the factor `2` in $\|\tilde{\theta}_t - \tilde{\theta}_t'\| \le L_\theta^* / (n \ell_{\theta\theta})$ while lines 241 and 258–259 include `2`; and `Appendix.tex:257` writes $\ell \|w - w'\| / \ell_{\theta\theta}$ instead of $2 L_\theta^* / (n \ell_{\theta\theta})$.
  - `ProjectedAscent.lean` and `PrimalGapBounds.lean` initialize at `P 0 ∈ Θ`, preserve the exact smooth rate constant `1/2`, include the factor `2` throughout `approximate2` and `lemma_min_gap`, and handle `L = 0` and integer rounding via `chooseAscentSteps`.

### 4. Nonconvex–Nonconcave Bounds (`Metric.tex:236-267`; `Appendix.tex:294-346`)

1. **Missing exponential factor and stepsize/contraction hypotheses in Lemma 2 (`Metric.tex:239-243`, `Appendix.tex:309-330`)**:
   - **Discrepancy**: In Parts 1 & 3 (diminishing stepsizes $c_0 / t$), discrete harmonic Gronwall yields $\prod_{i=1}^s (1 + c_0 \ell_{\theta\theta}/i) \le \exp(c_0 \ell_{\theta\theta}) s^{c_0 \ell_{\theta\theta}}$ rather than $s$, requiring $c_0 \ell_{\theta\theta} \le 1$ and an explicit $\exp(c_0 \ell_{\theta\theta})$ factor in $\lambda_p, \lambda_e$. In Parts 2 & 4 (constant stepsize $c_0$ with rate $D \eta^s$), sensitivity grows as $(1 + c_0 \ell_{\theta\theta})^s$, requiring $(1 + c_0 \ell_{\theta\theta}) \eta \le 1$ so the bound scales as $O(1/\gamma)$. Parts 3 & 4 also contain typos ($D_p / s$, $r_S(w, \theta)$, $\theta_e^\gamma(w)$ for $D_e / s$, $r_S(w^*, \theta)$, $\theta_e^\gamma(S)$).
   - **Counterexample witnesses**: [`not_sufficient_diminishing_without_step_bound`](Papers/arxiv_2206_04502/NonconvexNonconcave.lean) and [`not_sufficient_const_without_contraction_bound`](Papers/arxiv_2206_04502/NonconvexNonconcave.lean) in `NonconvexNonconcave.lean`.
   - **Repaired formalization**: [`sufficient_diminishing_pop`](Papers/arxiv_2206_04502/NonconvexNonconcave.lean), [`sufficient_const_pop`](Papers/arxiv_2206_04502/NonconvexNonconcave.lean), [`sufficient_diminishing_emp`](Papers/arxiv_2206_04502/NonconvexNonconcave.lean), and [`sufficient_const_emp`](Papers/arxiv_2206_04502/NonconvexNonconcave.lean) in `NonconvexNonconcave.lean`.

2. **Missing factor of $2$ in Lemma 3 and Theorem 4 (`Metric.tex:261, 266`; `Appendix.tex:345-346`)**:
   - **Discrepancy**: Optimizing $L \epsilon + L \lambda_p \epsilon / \gamma + \gamma$ at $\gamma = \sqrt{L \lambda_p \epsilon}$ equals $L \epsilon + 2 \sqrt{L \lambda_p \epsilon}$, not $L \epsilon + \sqrt{L \lambda_p \epsilon}$; similarly Theorem 4 requires $2 \sqrt{L \lambda_e / n}$, not $\sqrt{L \lambda_e / n}$.
   - **Counterexample witnesses**: [`not_lemma_ncncp_without_factor_two`](Papers/arxiv_2206_04502/NonconvexNonconcave.lean) and [`not_thm_ncncpg_without_factor_two`](Papers/arxiv_2206_04502/NonconvexNonconcave.lean) in `NonconvexNonconcave.lean`.
   - **Repaired formalization**: [`lemma_ncncp`](Papers/arxiv_2206_04502/NonconvexNonconcave.lean), [`thm_ncncpg_upTo`](Papers/arxiv_2206_04502/NonconvexNonconcave.lean), [`thm_ncncpg`](Papers/arxiv_2206_04502/NonconvexNonconcave.lean), and [`thm_ncncpg_combined`](Papers/arxiv_2206_04502/NonconvexNonconcave.lean).

### 5. GAN Example and Linear-Discriminator Capacity (`Metric.tex:54-62`; `Comparison_GDA_GDMax.tex:113-114`; `Appendix.tex:522-527`)

- **Full column rank dimension (`Comparison_GDA_GDMax.tex:113-114`, Lemma 6)**: The matrix $Q_S$ has $m$ rows and $2n$ columns ($\Phi(x_1), \dots, \Phi(x_n), \Phi(G_{w^*}(y_1)), \dots, \Phi(G_{w^*}(y_n))$), yet the statement writes $m > n$ (and $G_w(y_i)$ for $G_{w^*}(y_i)$). Full column rank $2n$ is impossible whenever $m < 2n$, including $m > n$ cases such as $n = 2, m = 3$. Additionally, `Appendix.tex:525` writes covariance $I_m / \sqrt{m}$ (vs. $I_m / m$ implied by `Comparison_GDA_GDMax.tex:105`) and a minus sign before $\sqrt{n}$.
  - **Counterexample witnesses**: [`not_fullColumnRank_of_lt_two_mul`](Papers/arxiv_2206_04502/GanExample.lean) and [`exists_n_m_gt_not_fullColumnRank`](Papers/arxiv_2206_04502/GanExample.lean) in `GanExample.lean`.
  - **Repaired formalization**: [`lemma_capacity_gan`](Papers/arxiv_2206_04502/GanExample.lean) and [`capacity_gan_empMaxSet_norm_ge`](Papers/arxiv_2206_04502/GanExample.lean) under $m \ge 2n$ and sub-Gaussian feature concentration.
- **GAN concavity domain and $\delta$ (`Metric.tex:54-62`, Example 3)**: Line 54 writes $\phi(u) = -\infty$ for $u \le 0$ while line 61 evaluates $\phi(1)$ and $\phi(1 - 0)$ and `Comparison_GDA_GDMax.tex:108` assumes $|\phi'(\lambda)| \le L_\phi$ on $[0, 1]$; line 62 writes $\delta$ for the failure probability of separation without introducing the symbol in line 59. Formalized with real-valued concave $\phi : \mathbb{R} \to \mathbb{R}$ and explicit probability bound $\delta$ (`example_gan_min_gap_ge`, `gan_separation_prob_of_pairwise` in `GanExample.lean`).

### 6. GDA vs. GDMax Bounds and Quadratic Example (`Comparison_GDA_GDMax.tex:20-95`; `Appendix.tex:465-509`)

1. **Tail bound `+ 2δ` vs. `+ δ` in Theorem 5 (`Comparison_GDA_GDMax.tex:28`, `Appendix.tex:477`)**:
   - **Discrepancy**: $|f(w, \theta; z)| \le 1$ gives $|r(w)| \le 1$, so $|r(w_S^{A,T}) - r(w_S^{A_0,T})| \le 2$ (not $\le 1$) on the complement event of probability $\le \delta$, yielding $+ 2\delta$ instead of $+\delta$ (and `Appendix.tex:475` omits the factor `4` in $4 L_\theta^* C_e / \sqrt{n}$).
   - **Counterexample witness**: [`not_populated_primal_gap_one_delta`](Papers/arxiv_2206_04502/GdaVsGdmax.lean) in `GdaVsGdmax.lean`.
   - **Repaired formalization**: [`populated_primal_gap`](Papers/arxiv_2206_04502/GdaVsGdmax.lean).

2. **Missing $\exp(c_0 \ell)$ in Lemma 4 and Lemma 5 (`Comparison_GDA_GDMax.tex:47, 93`; `Appendix.tex:487-509`)**:
   - **Discrepancy**: Discrete harmonic Gronwall gives $\prod_{k=1}^T (1 + c_0 \ell / k) \le \exp(c_0 \ell) T^{c_0 \ell}$, not $T^{c_0 \ell}$ (`Appendix.tex:504, 506` also write typos $c_0 d_t / t$ and $L / \ell$ for $c_0 \ell d_t / t$ and $L_0 / \ell$).
   - **Counterexample witnesses**: [`not_lemma_gda_stab_without_exp`](Papers/arxiv_2206_04502/GdaVsGdmax.lean), [`not_gda_bounded_without_exp_T1`](Papers/arxiv_2206_04502/GdaVsGdmax.lean), and [`not_gda_bounded_without_exp_T100`](Papers/arxiv_2206_04502/GdaVsGdmax.lean) in `GdaVsGdmax.lean`.
   - **Repaired formalization**: [`lemma_gda_stab`](Papers/arxiv_2206_04502/GdaVsGdmax.lean) and [`lemma_gda_bounded`](Papers/arxiv_2206_04502/GdaVsGdmax.lean).

3. **Exponent of $L_{\Theta_\theta^{GDA}}$ and missing $\exp(c_0 \ell)$ in Proposition 1 (`Comparison_GDA_GDMax.tex:58`)**:
   - **Discrepancy**: Substituting $\epsilon^{GDA} = 2 \exp(c_0 \ell) L_\Theta T^{c_0 \ell} / (n \ell)$ into $\sqrt{4 L_\Theta \ell C_p^2 \epsilon} + \epsilon L_\Theta$ cancels $\ell$ in the square root and yields $L_\Theta \sqrt{8 C_p^2} \sqrt{\exp(c_0 \ell) T^{c_0 \ell} / n} + 2 \exp(c_0 \ell) L_\Theta^2 T^{c_0 \ell} / (n \ell)$, rather than $(L_{\Theta_\theta^{GDA}})^{3/2} \sqrt{8 C_p^2 / \ell} \sqrt{T^{c_0 \ell} / n} + 2 L_{\Theta_\theta^{GDA}}^2 T^{c_0 \ell} / (n \ell)$.
   - **Counterexample witness**: [`not_primal_risk_GDA_without_exp`](Papers/arxiv_2206_04502/GdaVsGdmax.lean) in `GdaVsGdmax.lean`.
   - **Repaired formalization**: [`prop_primal_risk_GDA`](Papers/arxiv_2206_04502/GdaVsGdmax.lean).

4. **Scaling `-θ² / (2n)` vs. `-θ² / (2n²)` in Example 4 (`Comparison_GDA_GDMax.tex:71-78`)**:
   - **Discrepancy**: Line 71 writes $-\theta^2 / (2n)$, which yields $r_S(w) = \frac{n}{2}(w/n^2 - m_S)^2$, $r(w) = w^2 / (2n^3)$, and vanishing $\zeta_{gen}^P = 1/(2n)$, whereas the formulas $r_S(w) = \frac{n^2}{2}(w/n^2 - m_S)^2$, $r(w) = w^2 / (2n^2)$, and $\zeta_{gen}^P = 1/2$ in lines 74–78 correspond to $-\theta^2 / (2n^2)$ (and $E_S[(\sum z_i)^2]$ is printed without caret in line 78; from $(0,0)$, GDMax reaches $w_S$ in two steps via $\theta_S^*(0)$, or one step from $(0, \theta_S^*(0))$).
   - **Formal comparison**: Both the literal (`ex2ObjLiteral`) and repaired (`ex2ObjRepaired`) scalings are proved in [`ex2_literal_genErr_eq`](Papers/arxiv_2206_04502/GdaVsGdmaxExamples.lean) and [`ex2_repaired_genErr_eq`](Papers/arxiv_2206_04502/GdaVsGdmaxExamples.lean) in `GdaVsGdmaxExamples.lean`.

### 7. Proximal Point Population Primal-Dual Risk Iterate and Stepsize (`Appendix.tex:656-659`)

- **Compiled text**: States the bound at $(w_S^t, \theta_S^t)$ while the preceding prose specifies the time-averaged iterates $(\bar{w}_S^t, \bar{\theta}_S^t)$ of Lemma 15 (`Appendix.tex:651-654`), and omits the stepsize condition linking $\gamma$ to $\ell$ so $(C_e^2 + (C_e^w)^2) / (2 \gamma T) \le \ell (C_e^2 + (C_e^w)^2) / T$.
- **Repaired formalization**: [`thm_ppa_pop_pd_risk`](Papers/arxiv_2206_04502/ProximalPoint.lean) in `ProximalPoint.lean` is proved for the averaged iterate `ppaAvgIter` under `1 / (2 * ℓ) ≤ γ`.

### 8. Standing Domain and Minimizer Conventions

- **Global concavity/convexity (`ConcaveOn ℝ univ` / `ConvexOn ℝ univ`)**: In Lemma 1, Theorem 3, Theorem 5, Theorem 7, Theorem 8, and Theorem 9 (and supporting lemmas Lemma 8–Lemma 12, Proposition 1, and Lemma 14–Lemma 15), the formalization strengthens domain-restricted concavity in $\theta$ (and convexity in $w$ for convex–concave primal–dual results) to global `ConcaveOn ℝ univ` / `ConvexOn ℝ univ`, matching `HasLipschitzGrad` on the ambient inner product space.
- **Explicit minimizer witnesses (`hwStar` / `hwStarMin`)**: Rather than deriving existence of $w^* \in \arg\min_{w \in W} r(w)$ from `IsCompact W`, Theorem 3, Theorem 4, Theorem 5, Lemma 11, and Lemma 13 take explicit minimizer witnesses `hwStar : wStar ∈ W` and `hwStarMin : IsMinOn (primalPopRisk f Pz Θ) W wStar`, generalizing the compactness hypothesis to arbitrary sets `W` admitting a minimizer.
