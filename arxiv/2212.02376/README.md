# Formalization of `arXiv:2212.02376v4`: *DIAMOND: Taming Sample and Communication Complexities in Decentralized Bilevel Optimization*

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the decentralized stochastic bilevel optimization paper *DIAMOND: Taming Sample and Communication Complexities in Decentralized Bilevel Optimization* (`arXiv:2212.02376v4`) by Peiwen Qiu, Yining Li, Zhuqing Liu, Prashant Khanduri, Jia Liu, Ness B. Shroff, Elizabeth Serena Bentley, and Kurt Turck.

All definitions, intermediate lemmas, main theorems, non-vacuity certificates, and formalization notes counterexamples compile with zero `sorry`s strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external theorem axioms and zero conjecture hypotheses.

## Formalization Notes

This document records mathematical statement discrepancies and minor typographical adjustments identified while formalizing the compiled source archive (*DIAMOND: Taming Sample and Communication Complexities in Decentralized Bilevel Optimization*, `arXiv:2212.02376v4`) in Lean 4. Every counterexample and amended theorem below is machine-checked in `Papers/arxiv_2212_02376/` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and joint satisfiability of the amended assumptions is certified on a non-degenerate 3-agent stochastic witness by `Papers.arxiv_2212_02376.witness_joint_satisfiability` (`WitnessRate.lean`).

### Statement Discrepancies and Machine-Checked Counterexamples

### 1. Squared Mixed-Hessian Norm Bound in Assumption 2

- **Source location**: `Sec5_ConvergenceAnalysis.tex:80` (Assumption 2, item 5, `arXiv:2212.02376v4`).
- **Printed statement**: Requires $\lVert \nabla_{xy}^2 g_i(x, y) \rVert^2 \le C_{g_{xy}}$ (`LowerLevelAssumptionVerbatim` in `Defs.lean`).
- **Note**: With $C_{g_{xy}} < 1$, squaring the operator norm allows $\lVert \nabla_{xy}^2 g_i(x, y) \rVert$ to reach $\sqrt{C_{g_{xy}}} > C_{g_{xy}}$, so Lemma 1's Lipschitz constant $L_y = C_{g_{xy}} / \mu_g$ and Lemma 3's bias bound fail. Specifically, for $f_0 \equiv 0$, $g_0(x, y) = y^2 / 2 - (1/2) x y$, $\mu_g = 1$, and $C_{g_{xy}} = 1/4$, one has $\lVert \nabla_{xy}^2 g_0 \rVert^2 = 1/4 \le C_{g_{xy}}$ while $y^*(x) = x / 2$ has Lipschitz constant $1/2 > 1/4 = L_y$.
- **Counterexample theorem**: `Papers.arxiv_2212_02376.counterexample_asmp_lo_squared_bound` (`ErrataCounterexamples.lean`).
- **Formalization**: `LowerLevelAssumption` (`Defs.lean`) uses the unsquared operator-norm bound $\lVert \nabla_{xy}^2 g_i(x, y) \rVert \le C_{g_{xy}}$, restoring Lemma 1 (`lemma_lip_yStar`, `lemma_lip`) and Lemma 3 (`lemma_bias`).

### 2. Unrooted Lipschitz Constant $L_K$ in Lemma 2

- **Source location**: `Sec5_ConvergenceAnalysis.tex:116-127` (Lemma 2, `arXiv:2212.02376v4`).
- **Printed statement**: States $\mathbb{E}_{\bar{\xi}}[\lVert \hat{\nabla} f_i(x_1, y_1; \bar{\xi}) - \hat{\nabla} f_i(x_2, y_2; \bar{\xi}) \rVert] \le L_K (\lVert x_1 - x_2 \rVert + \lVert y_1 - y_2 \rVert)$ while defining $L_K$ without a square root (matching $L_K^2$ in Lean: `BilevelParams.L_K_sq K`).
- **Note**: When the unrooted expression is less than $1$, the mean-square constant $L_K^2$ is strictly smaller than its square root. On $f_0(x, y) = x^2 / 8$, $g_0(x, y) = y^2 / 2 - x y$ with deterministic oracle and $K = 1$, all standing assumptions hold with $L_K^2 = 1/8$, yet $\mathbb{E}[\lVert \hat{\nabla} f_0(1, 0) - \hat{\nabla} f_0(0, 0) \rVert] = 1/4 > 1/8 = L_K^2 (\lVert 1 - 0 \rVert + \lVert 0 - 0 \rVert)$.
- **Counterexample theorem**: `Papers.arxiv_2212_02376.counterexample_lemma_lip_sg_unrooted` (`ErrataCounterexamples.lean`).
- **Formalization**: `BilevelParams.L_K_sq K` (`Defs.lean`) denotes the unrooted polynomial expression used as $L_K^2$ in `lemma_lip_sg_sq` (`HypergradientBounds.lean`) and Lemmas 6 and 8, while `BilevelParams.L_K K = √(pm.L_K_sq K)` gives the sharp expected-norm Lipschitz constant in `lemma_lip_sg` (`HypergradientBounds.lean`).

### 3. Vanishing Denominator in $\bar{c}_u$ and $c_\eta$ in Theorem 1

- **Source location**: `Sec5_ConvergenceAnalysis.tex:144,149` (Theorem 1, `arXiv:2212.02376v4`).
- **Printed statement**: Defines $\bar{c}_u = \min\left\{\frac{1}{48 L_K^2}, \frac{1}{3 \bar{c}_\eta}\right\}$ (`BilevelParams.printedCBarU`) and $c_\eta = \frac{6 L_f \bar{c}_\eta + m}{3 L_f m (1 - 3 \bar{c}_u \bar{c}_\eta)}$.
- **Note**: Because $\bar{c}_\eta \ge 160 L_K^2 m \ge 160 L_K^2 > 16 L_K^2$, we always have $\frac{1}{3 \bar{c}_\eta} \le \frac{1}{48 L_K^2}$, so $\bar{c}_u = \frac{1}{3 \bar{c}_\eta}$ identically and $1 - 3 \bar{c}_u \bar{c}_\eta = 0$, making the denominator in $c_\eta$ vanish for all positive problem parameters.
- **Counterexample theorem**: `Papers.arxiv_2212_02376.counterexample_printed_cBarU_zero_denom` (`ErrataCounterexamples.lean`).
- **Formalization**: `BilevelParams.cBarU` (`Algorithm.lean`) replaces $\frac{1}{3 \bar{c}_\eta}$ by $\frac{1}{6 \bar{c}_\eta}$, guaranteeing $1 - 3 \bar{c}_u \bar{c}_\eta \ge 1/2$ (`BilevelParams.one_sub_three_cBarU_cBarEta_ge_half` in `HypergradientBounds.lean`).

### 4. Linear vs. Quadratic $L_f$ Dependence in $\bar{c}_y$ and $c_\beta$ in Theorem 1 and Lemma 9

- **Source location**: `Sec5_ConvergenceAnalysis.tex:143,149,293-304` (Theorem 1 and Lemma 9, `arXiv:2212.02376v4`).
- **Printed statement**: Defines $\bar{c}_y = \min\left\{\sqrt{\frac{L_f}{2 L_y^2 m}}, \sqrt{\frac{L_f}{10 L_y^2 m^2}}\right\}$ (`BilevelParams.printedCBarY`) and $c_\beta = \frac{8 L_f}{m L_{\mu_g} \bar{c}_y}$ (`BilevelParams.printedCBeta`) linearly in $L_f$ rather than quadratically in $L_f^2$, while Step 6 cancels the upper-level descent error term $2 L_f^2 \alpha_t \mathbb{E}[\lVert y^*(x_t) - y_t \rVert^2] / m$.
- **Note**: For large $L_f$ (witnessed explicitly on a single-agent system with $f_0(x, y) = 200 \sin y$, $g_0(x, y) = y^2 / 2 - x y$, $L_f = 200$, $\mu_g = 1$, $L_g = 2$, $x_0 = 0$, $y_0 = \pi/2$), the printed $\bar{c}_y$ and $c_\beta$ satisfy all Theorem 1 step-size hypotheses yet violate Lemma 9's potential descent inequality at $t = 0$.
- **Counterexample theorem**: `Papers.arxiv_2212_02376.counterexample_printed_cBeta_potential_descent` (`ErrataCounterexamples.lean`).
- **Formalization**: `BilevelParams.cBarY` and `BilevelParams.cBeta` (`Algorithm.lean`) use $L_f^2$ (`BilevelParams.L_f ^ 2`), under which Step 6 (`lemma_descent_potential_function` in `PotentialDescent.lean`) holds unconditionally.

### Additional Typographical and Asymptotic Notes

- **Typographical misprints in Theorem 1 and Lemma 7 (`Sec5_ConvergenceAnalysis.tex:141,145,246`)**: Line 145 prints $\bar{c}_r$ in place of $\bar{c}_\gamma$ in $c_\gamma$ (`BilevelParams.cGamma` in `Algorithm.lean`), and line 246 prints $2 r_{t+1}^2 \sigma_g^2$ in place of $2 \gamma_{t+1}^2 \sigma_g^2$ (`lemma_error_g`, `lemma_error_g_sum` in `MomentumTracking.lean`). Line 141 defines $\eta_{t+1} = c_\eta \alpha_t^2$ and $\gamma_{t+1} = c_\gamma \alpha_t^2$ for $t \ge 0$ leaving $\eta_0, \gamma_0$ implicit; `BilevelParams.theoremSchedule` (`Algorithm.lean`) sets $\eta_0 = \gamma_0 = 1$, matching $\mathbf{p}_{i,-1} = \mathbf{v}_{i,-1} = \mathbf{0}$ (`Sec4_Algorithm.tex:54`) and the $t = 0$ variance bounds in Step 7 (`Sec5_ConvergenceAnalysis.tex:313-314`). Lemmas 6 and 8 (`Sec5_ConvergenceAnalysis.tex:229-231,271-274`) use `L_K² = pm.L_K_sq K`.
- **Step-size ceiling in Theorem 1 (`Sec5_ConvergenceAnalysis.tex:154-156`)**: `BilevelParams.alphaMax` (`Algorithm.lean`) tightens $\frac{\bar{c}_u (1 - \lambda)^2}{30}$ to $\frac{\bar{c}_u (1 - \lambda)^3}{40}$ and explicitly includes $(1 - \lambda)/2$, $1/\sqrt{c_\eta}$, and $1/\sqrt{c_\gamma}$ so that $\eta_{t+1}, \gamma_{t+1} \le 1$ and the $x$- and $u$-consensus error cancellations hold in Lemma 9 (`descent_buckets_pointwise`).
- **Step 7 telescoping constants (`Sec5_ConvergenceAnalysis.tex:312-315`)**: `step7_convMetric_bound` (`FiniteHorizonRate.lean`) includes $1$ inside $\min\{1, 4 L_f^2 / m, 2 / (1 - \lambda)\}$ (matching the $\alpha_t / \alpha_T \ge 1$ lower bound on the upper-level gradient norm term) and includes the agent-count factor $m$ in the initial variance terms $2 m \sigma_f^2 / (\bar{c}_\eta \alpha_{-1} \alpha_T T)$ and $2 m \sigma_g^2 / (\bar{c}_\gamma \alpha_{-1} \alpha_T T)$ coming from $\mathbb{E}[\lVert e_0^f \rVert^2] \le m \sigma_f^2$ and $\mathbb{E}[\lVert e_0^g \rVert^2] \le m \sigma_g^2$.
- **Ratio in Step 7 truncation depth (`Sec5_ConvergenceAnalysis.tex:140,316`, Theorem 1)**: Line 316 prints $\mu_g / L_g$ where line 140 specifies $L_g / \mu_g$; `theoremK` (`RateSchedule.lean`) uses $L_g / \mu_g$.
- **Polylogarithmic factors in Theorem 1 and Corollary 1 (`Sec5_ConvergenceAnalysis.tex:159-161,170-172`)**: Because $K = \Theta(\log T)$ enters $L_K^2 = \Theta((\log T)^3)$ and $\omega^{1/3} = \Omega(\alpha_{\max}^{-1}) = \Omega((\log T)^3)$, the $\sigma_f^2$, $\sigma_g^2$, and initial consensus terms carry $(\log T + 1)^4$ and $(\log T + 1)^3$ factors in Theorem 1 (`theorem1_tilde_O` in `ConvergenceRate.lean`), yielding $(\log(1/\varepsilon) + 1)^6$ communication and $(\log(1/\varepsilon) + 1)^7$ sample polylogarithmic factors in Corollary 1 (`corollary1_complexity_of_le_one` in `ComplexityBounds.lean`), and $(\log T + 1)^6$, $(\log(1/\varepsilon) + 1)^9$, $(\log(1/\varepsilon) + 1)^{10}$ on the 3-agent witness (`WitnessRate.lean` where $\sigma_f = 5 + K$), preserving Theorem 1's stated $\tilde{O}(T^{-2/3})$ convergence rate and yielding $\tilde{O}(\varepsilon^{-3/2})$ complexities (where printed Corollary 1 writes $O(\varepsilon^{-3/2})$, suppressing polylogarithmic factors).
- **$K$-independent variance in Assumption 4 vs. coupled Neumann variance (`Sec5_ConvergenceAnalysis.tex:92-93,170-172`)**: `corollary1_comm_complexity`, `corollary1_sample_complexity`, and `corollary1_complexity_of_le_one` (`ComplexityBounds.lean`) inherit Assumption 4's $K$-independent upper-level variance bound $\sigma_f$ uniformly over $T \ge 1$ (non-vacuous e.g. when $C_{f_y} = 0$ or when estimator variance is uniformly bounded in $K$). For genuinely coupled randomized Neumann estimators (`Sec4_Algorithm.tex:40-46` with $k(K) \sim \mathcal{U}\{0,\dots,K-1\}$ and $C_{f_y}, C_{g_{xy}} > 0$), the variance grows as $\Omega(K)$, which is handled explicitly on the coupled 3-agent stochastic witness (`QuadraticInstances.lean`, `WitnessRate.lean`) using $\sigma_f = 5 + K = \Theta(\log T)$.

## Source & Attribution

- **Title**: *DIAMOND: Taming Sample and Communication Complexities in Decentralized Bilevel Optimization*
- **Author(s)**: Peiwen Qiu, Yining Li, Zhuqing Liu, Prashant Khanduri, Jia Liu, Ness B. Shroff, Elizabeth Serena Bentley, Kurt Turck
- **Copyright**: Copyright © 2022 Peiwen Qiu, Yining Li, Zhuqing Liu, Prashant Khanduri, Jia Liu, Ness B. Shroff, Elizabeth Serena Bentley, Kurt Turck (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.02376 (`arXiv:2212.02376v4`); arXiv cs.LG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope & Formalization Notes

- **Compiled source scope**: Covers the full compiled LaTeX chain rooted at `main.tex` (`symbols_commands.tex`, `Abstract.tex`, `Sec1_Introduction_New.tex`, `Sec2_RelatedWork.tex`, `Sec3_Preliminary.tex`, `Sec4_Algorithm.tex`, `Sec5_ConvergenceAnalysis.tex`, `Sec6_Numerical.tex`, `Sec7_Conclusion.tex`). Un-`\input`ed files (`Sec1_Introduction.tex`, `Appendix_Proof.tex`) are excluded from compilation and from this formalization. Empirical numerical experiments (`Sec6_Numerical.tex`, Figures 1–3 on MNIST/CIFAR-10/a9a) and the prose conclusion (`Sec7_Conclusion.tex`) contain no theorem claims.
- **Amended statement discrepancies**: Four literal printed discrepancies in `Sec5_ConvergenceAnalysis.tex` are demonstrated by machine-checked counterexamples in `Papers/arxiv_2212_02376/ErrataCounterexamples.lean` and amended across the formalization; see [Formalization Notes](#formalization-notes) for exact statements, `.tex` line numbers, and counterexample theorems:
  1. Assumption 2 item 5: unsquared cross-Hessian norm bound `‖∇²_{xy} g_i‖ ≤ C_{g_{xy}}` in `LowerLevelAssumption` vs. literal squared bound in `LowerLevelAssumptionVerbatim` (`counterexample_asmp_lo_squared_bound`).
  2. Lemma 2: rooted `L_K = √(L_K_sq K)` for expected-norm Lipschitz continuity (`lemma_lip_sg`) vs. `L_K² = L_K_sq K` for mean-square Lipschitz continuity (`lemma_lip_sg_sq`, `counterexample_lemma_lip_sg_unrooted`).
  3. Theorem 1: repaired `\bar{c}_u = min{1/(48 L_K²), 1/(6 \bar{c}_η)}` (`BilevelParams.cBarU`) avoiding division by zero in `c_η` (`counterexample_printed_cBarU_zero_denom`).
  4. Theorem 1 & Lemma 9: `L_f²` in `\bar{c}_y` and `c_β` (`BilevelParams.cBarY`, `BilevelParams.cBeta`) vs. literal `L_f` (`counterexample_printed_cBeta_potential_descent`).
- **Additional typographical and asymptotic clarifications**:
  - `Sec5_ConvergenceAnalysis.tex:141,145,246` (Theorem 1 & Lemma 7): `cGamma` uses `\bar{c}_γ` in place of misprinted `\bar{c}_r`, `theoremSchedule` initializes `η_0 = γ_0 = 1`, and `lemma_error_g` / `lemma_error_g_sum` use `2 γ_{t+1}² σ_g²` in place of misprinted `2 r_{t+1}² σ_g²`; Lemmas 6 and 8 (`Sec5_ConvergenceAnalysis.tex:229-231,271-274`) likewise use `L_K² = pm.L_K_sq K`.
  - `Sec5_ConvergenceAnalysis.tex:154-156` (Theorem 1): `BilevelParams.alphaMax` strengthens `\bar{c}_u (1 - λ)² / 30` to `\bar{c}_u (1 - λ)³ / 40` and explicitly includes `(1 - λ) / 2`, `1 / √(c_η)`, and `1 / √(c_γ)` so `η_{t+1}, γ_{t+1} ≤ 1`.
  - `Sec5_ConvergenceAnalysis.tex:312-315` (Step 7): `step7_convMetric_bound` restores `1` in `min {1, 4 L_f² / m, 2 / (1 - λ)}` and the agent-count factor `m` in the initial momentum variance terms `2 m σ_f² / (\bar{c}_η α_{-1} α_T T)` and `2 m σ_g² / (\bar{c}_γ α_{-1} α_T T)`.
  - `Sec5_ConvergenceAnalysis.tex:140,316` (Theorem 1): line 316 prints `μ_g / L_g` where line 140 specifies `L_g / μ_g`; `theoremK` uses `L_g / μ_g`.
  - `Sec5_ConvergenceAnalysis.tex:92-93,159-161,170-172` (Assumption 4, Theorem 1, and Corollary 1): taking `K = Θ(log T)` makes `L_K² = Θ((log T)³)` and `ω^{1/3} = Ω(α_max⁻¹) = Ω((log T)³)`, yielding `(log T + 1)^4` polylogarithmic factors in Theorem 1 (`theorem1_tilde_O`) and `(log(1/ε) + 1)^6` / `(log(1/ε) + 1)^7` in Corollary 1 (`corollary1_comm_complexity`, `corollary1_sample_complexity`, `corollary1_complexity_of_le_one`) under Assumption 4's `K`-independent `σ_f` (valid e.g. when `C_{f_y} = 0`), while coupled Neumann estimators incur `σ_f = Ω(K)` and yield `(log T + 1)^6` / `(log(1/ε) + 1)^9` / `(log(1/ε) + 1)^{10}` on the 3-agent witness (`witness_theorem1_rate`, `witness_complexity_of_le_one` where `σ_f = 5 + K`), preserving Theorem 1's stated `Õ(T^{-2/3})` rate and yielding `Õ(ε^{-3/2})` complexities (where printed Corollary 1 writes `O(ε^{-3/2})`, suppressing polylogarithmic factors).

## Paper-to-Lean Declaration Map

| Paper Item (`arXiv:2212.02376v4`) | Source Location | Lean Declaration(s) |
|:--- |:--- |:--- |
| Decentralized bilevel problem & consensus reformulation | `Sec1_Introduction_New.tex:13-21`, `Sec3_Preliminary.tex:17-26` | `DecentralizedBilevelProblem`, `lowerArgMin`, `IsConsensus`, `consensusUpperObj_eq_globalUpperObj` |
| Definitions 1–3 (`ε`-stationary point, sample & comm. complexities) | `Sec3_Preliminary.tex:35-53` | `DecentralizedBilevelProblem.stationaryPointMetric`, `IsEpsStationaryPoint`, `sampleComplexity`, `commComplexity` |
| Consensus network `(G, M)` & Metropolis weights | `Sec4_Algorithm.tex:9-25` | `ConsensusNetwork`, `metropolisConsensusNetwork`, `metropolisConsensusNetwork_lam_lt_one` |
| Algorithm 1 (`DIAMOND`) & Eq. (3)–(10) | `Sec4_Algorithm.tex:28-105` | `algMeasure`, `DiamondInit`, `DiamondSchedule`, `diamondIter`, `gradient_localUpperObj_eq` |
| Convergence metric & Lyapunov potential `W_t` | `Sec5_ConvergenceAnalysis.tex:47-55,287-291` | `DecentralizedBilevelProblem.convMetric`, `potentialBase`, `potentialW` |
| Assumptions 1–4 | `Sec5_ConvergenceAnalysis.tex:58-97` | `UpperLevelAssumption`, `LowerLevelAssumption`, `StochasticBilevelOracle`, `StochasticObjAssumption`, `StochasticGradAssumption` |
| Lemma 1: implicit/surrogate Lipschitz bounds | `Sec5_ConvergenceAnalysis.tex:101-114` | `lemma_lip_surrogate`, `lemma_lip_yStar`, `lemma_lip_hypergrad`, `lemma_lip`, `hasLipschitzGrad_globalUpperObj` |
| Lemma 2: stochastic hypergradient Lipschitz | `Sec5_ConvergenceAnalysis.tex:116-127` | `lemma_lip_sg_sq`, `lemma_lip_sg` |
| Lemma 3: Neumann truncation bias | `Sec5_ConvergenceAnalysis.tex:129-135` | `lemma_bias`, `norm_biasVec_le`, `norm_biasVec_le_inv_T` |
| Lemma 4: upper-level descent | `Sec5_ConvergenceAnalysis.tex:182-193` | `lemma_upper_level_pointwise`, `lemma_upper_level` |
| Lemma 5: lower-level tracking error | `Sec5_ConvergenceAnalysis.tex:206-215` | `lemma_err_y_pointwise`, `lemma_err_y_sum_specialized`, `lemma_err_y` |
| Lemma 6: upper-level momentum error | `Sec5_ConvergenceAnalysis.tex:225-234` | `lemma_error_f`, `lemma_error_f_sum` |
| Lemma 7: lower-level momentum error | `Sec5_ConvergenceAnalysis.tex:242-250` | `lemma_error_g`, `lemma_error_g_sum` |
| Lemma 8: consensus & iterate bounds | `Sec5_ConvergenceAnalysis.tex:258-277` | `lemma_iterates_x`, `lemma_iterates_u`, `lemma_iterates_xdiff`, `lemma_iterates_p_diff`, `lemma_iterates` |
| Lemma 9: Step 6 descent | `Sec5_ConvergenceAnalysis.tex:286-306` | `potentialBase_sub_pointwise`, `lemma_descent_potential_function` |
| Step 7 finite-horizon telescoping | `Sec5_ConvergenceAnalysis.tex:308-321` | `step7_convMetric_bound`, `step7_stationaryPointMetric_bound` |
| Theorem 1: `Õ(T^{-2/3})` convergence rate | `Sec5_ConvergenceAnalysis.tex:139-163` | `theoremK`, `omegaShift`, `theorem1_convMetric`, `theorem1_tilde_O`, `theorem1_stationaryPointMetric` |
| Corollary 1: `Õ(ε^{-3/2})` sample & communication complexities | `Sec5_ConvergenceAnalysis.tex:170-172` | `diamondReaches_of_theorem1`, `corollary1_comm_complexity`, `corollary1_sample_complexity`, `corollary1_complexity_of_le_one` |
| Non-vacuity witness (3-agent stochastic path-graph problem) | `Sec5_ConvergenceAnalysis.tex:58-172` | `witnessProblem`, `witnessNet`, `witnessInit`, `witness_theorem1_rate`, `witness_complexity_of_le_one`, `witness_joint_satisfiability` |

All declarations live in `namespace Papers.arxiv_2212_02376`.

## Module Architecture

### Reusable Library Modules (`PaperLib/`)

- `PaperLib/LinearAlgebra/Matrix/MetropolisConsensus.lean`: Symmetric doubly-stochastic Metropolis consensus weight matrices on finite `SimpleGraph`s, spectral-gap bound `Matrix.secondEigenvalueNorm`, and consensus contraction inequalities on `PiLp 2`.
- `PaperLib/Optimization/Bilevel/PartialHessian.lean`: Hilbert-space partial gradients, partial Hessians, and surrogate hypergradient (`partialGradX`, `partialGradY`, `partialHessXY`, `partialHessYY`, `surrogateHypergrad`), lower-level Hessian spectrum/contraction, and strongly convex minimizer existence.
- `PaperLib/Optimization/Bilevel/HypergradientSmoothnessExt.lean`: Strongly convex `C²` implicit solution map `y*(x)`, implicit function derivative and smoothness bounds (Ghadimi–Wang).
- `PaperLib/Optimization/Bilevel/NeumannEstimator.lean`: Truncated Neumann series stochastic hypergradient estimator, product-measure expectation, and exponential truncation bias (Hong et al.).
- `PaperLib/Optimization/Bilevel/NeumannSmoothness.lean`: Mean-square and expected-norm Lipschitz bounds for the truncated Neumann stochastic hypergradient estimator (Khanduri et al.).

### Paper Formalization Modules (`Papers/arxiv_2212_02376/`)

- `Defs.lean`: Consensus networks, decentralized bilevel problems, Definitions 1–3, convergence metric, and Assumptions 1–4.
- `Algorithm.lean`: Product probability spaces (`agentStepMeasure`, `stepMeasure`, `algMeasure`), Algorithm 1 (`diamondIter`), momentum errors, Lyapunov constants, and potential `potentialW`.
- `HypergradientBounds.lean`: Eq. (3) implicit hypergradient identity, Lemmas 1–3, and strict positivity of repaired Lyapunov/step-size parameters.
- `MeasureSplit.lean`: Carathéodory joint strong measurability and coordinate-splitting disintegration for `algMeasure`.
- `TrajectoryL2.lean`: Inductive `MemLp ... 2` trajectory bounds and Bochner integrability lemmas for `t ≤ T`.
- `UpperLowerDescent.lean`: Consensus tracking conservation, Nesterov co-coercivity, pointwise upper-level descent (Lemma 4), lower-level error recursion (Lemma 5), and deterministic consensus contractions (Lemma 8 parts 1–3).
- `MomentumTracking.lean`: Initial `t = 0` variance bounds and expectation-form momentum recursions (Lemmas 6–7 and Lemma 8 part 4).
- `ExpectationLemmas.lean`: Expectation-form Lemmas 4–5 and unified four-part Lemma 8 (`lemma_iterates`).
- `StepSizeSchedule.lean`: Properties of `α_t = (ω + t)^{-1/3}`, Lyapunov algebraic identities, and the 14 step-size ceiling inequalities for `alphaMax`.
- `PotentialBuckets.lean`: Pointwise bucket-cancellation bound across the seven Lyapunov error components.
- `PotentialDescent.lean`: Pointwise potential difference bound and Step 6 single-step Lyapunov potential descent (Lemma 9).
- `FiniteHorizonRate.lean`: Step 7 finite-horizon telescoping bounds on `convMetric` and `stationaryPointMetric`.
- `KPolynomialBounds.lean`: Logarithmic-to-polynomial bounds, `K`-scaling/cancellation laws, and initial `t = 0` expected potential bound `𝔼[𝔅_0]`.
- `RateSchedule.lean`: Horizon-dependent `K = Θ(log T)` (`theoremK`) and shift `ω = max {2, K^9 / α_{max,1}^3}` (`omegaShift`), verifying step-size conditions and `O((log T)^j / T^{2/3})` denominators.
- `ConvergenceRate.lean`: Theorem 1 explicit, asymptotic `Õ(T^{-2/3})`, and stationarity convergence rates.
- `ComplexityBounds.lean`: Trajectory reachability and Corollary 1 `Õ(ε^{-3/2})` sample and communication complexity bounds.
- `QuadraticInstances.lean`: Non-degenerate 3-agent heterogeneous stochastic witness on a 3-node path graph satisfying all Assumptions 1–4.
- `ErrataCounterexamples.lean`: Standard-Lean-axioms counterexamples witnessing the four discrepancies documented in `## Formalization Notes`.
- `WitnessRate.lean`: Specialization of Theorem 1 and Corollary 1 to `witnessInit` and the joint satisfiability certificate `witness_joint_satisfiability`.
