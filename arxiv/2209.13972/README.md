# On the Speed of Convergence of Piterbarg Constants (`arXiv:2209.13972v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Krzysztof Bisewski and Grigori Jasnovidov, *"On the speed of convergence of Piterbarg constants"* (`arXiv:2209.13972v2`, `speed_of_convergence_piterbarg_01_11_2022.tex`).

## Source & Attribution

- **Title**: *On the speed of convergence of Piterbarg constants*
- **Author(s)**: Krzysztof Bisewski, Grigori Jasnovidov
- **Copyright**: Copyright © 2022 Krzysztof Bisewski, Grigori Jasnovidov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.13972 (`arXiv:2209.13972v2`); arXiv math.PR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

All declarations live in `namespace Papers.arxiv_2209_13972` on the canonical two-sided fractional Brownian motion carrier `ProbabilityTheory.IsTwoSidedFBM (α / 2)` (`PaperLib.Probability.StochasticProcess.TwoSidedFbm` and `PaperLib.Probability.Gaussian.Extreme.FbmIncrements`) and are organized under [`Papers/arxiv_2209_13972/`](Papers/arxiv_2209_13972/):

- [`Papers/arxiv_2209_13972/Defs.lean`](Papers/arxiv_2209_13972/Defs.lean):
  - Piterbarg grids `piterbargGrid` ($G(\delta) = \delta\mathbb{Z}$ for $\delta \ne 0$, $G(0) = \mathbb{R}$) and discretized closed intervals `discretizedIcc` ($[a, b]_\eta = [a, b] \cap G(\eta)$), with mesh-$\delta$ approximation (`exists_mem_discretizedIcc_abs_sub_le`).
  - Drifted fractional Brownian motion `piterbargDriftProcess` ($Z_\alpha(t) = \sqrt{2} B_\alpha(t) - (1 + d)|t|^\alpha$), pathwise exponential supremum `piterbargSup`, continuous Piterbarg constant `piterbargConst` ($\mathcal{P}_\alpha(d, \mathcal{K})$), discrete Piterbarg constant `discretePiterbargConst` ($\mathcal{P}_\alpha^\delta(d, \mathcal{K})$), and truncated Piterbarg constant `truncatedPiterbargConst` ($\mathcal{P}_\alpha^\delta(d, \mathcal{K}; T)$).
  - Exact Brownian ($\alpha = 1$) supremum law, closed-form Piterbarg constants $\mathcal{P}_1(d, [0, \infty)) = 1 + 1/d$ (`piterbargConst_one_Ici`) and $\mathcal{P}_1(d, \mathbb{R}) = 1 + 2/d - 1/(2d + 1)$ (`piterbargConst_one_univ`), and the discrete-grid bridge (`discretePiterbargConst_one_Ici_eq`, `discretePiterbargConst_one_univ_eq`, `discretePiterbargConst_one_univ_eq_two_mul_sub`).
- [`Papers/arxiv_2209_13972/BrownianCase.lean`](Papers/arxiv_2209_13972/BrownianCase.lean):
  - **Theorem 2.3**: Exact Brownian ($\alpha = 1$) convergence rate
    $$\mathcal{P}_1(d, \mathcal{K}) - \mathcal{P}_1^\delta(d, \mathcal{K}) \sim -\frac{\zeta(1/2)}{\sqrt{\pi}} \sqrt{\delta} \cdot \mathcal{P}_1^\delta(d, \mathcal{K}) \quad (\delta \to 0^+)$$
    for $\mathcal{K} \in \{[0, \infty), \mathbb{R}\}$ (`piterbargConst_one_Ici_sub_discrete_isEquivalent`, `piterbargConst_one_univ_sub_discrete_isEquivalent`, `piterbargConst_one_sub_discretePiterbargConst_isEquivalent`), strict positivity of $-\zeta(1/2)/\sqrt{\pi}$ (`neg_riemannZeta_half_re_div_sqrt_pi_pos`), and concrete unconditional witness `exists_piterbargConst_one_speed_witness`.
- [`Papers/arxiv_2209_13972/FbmModulus.lean`](Papers/arxiv_2209_13972/FbmModulus.lean):
  - Dudley metric-entropy supremum bounds for two-sided fractional Brownian motion (`exists_fbm_unit_sup_bounds`).
  - **Lemma 3.2**: Uniform $L^p$ modulus-of-continuity bound
    $$\mathbb{E}\!\left[\sup_{t, s \in [0, T],\, |t - s| \le \delta} |B_\alpha(t) - B_\alpha(s)|^p\right]^{1/p} \le \mathcal{C}\, \delta^{\alpha/2} \sqrt{|\ln(\delta / T)|}$$
    for all $p, T > 0$, $\alpha \in (0, 2)$, and sufficiently small $\delta > 0$ (`exists_const_rpow_integral_fbmModulus_le_of_lt_quarter`, `exists_const_rpow_integral_fbmModulus_le`).
- [`Papers/arxiv_2209_13972/TailAndStandardized.lean`](Papers/arxiv_2209_13972/TailAndStandardized.lean):
  - Infinite-horizon crossing tail bounds (`exists_crossing_tail_bound_Ici`, `exists_crossing_tail_bound`), almost-sure boundedness above of $Z_\alpha(\cdot)$ (`ae_bddAbove_piterbargDriftProcess_univ`), uniform $L^q$ ($q > 1$) integrability of $\sup_{t \in \mathbb{R}} e^{Z_\alpha(t)}$ (`exists_gt_one_integrable_rpow_piterbargSup_univ`, `integrable_piterbargSup_of_nonempty`), and positivity/monotonicity bounds $1 \le \mathcal{P}_\alpha^\delta(d, \mathcal{K}) \le \mathcal{P}_\alpha(d, \mathcal{K})$ (`one_le_discretePiterbargConst`, `one_le_piterbargConst`, `piterbargConst_pos`, `discretePiterbargConst_le_piterbargConst`).
  - **Lemma 3.1 structural reductions**: Self-similarity tail equivalence with $V(t) = \frac{\sqrt{2} B_\alpha(t)}{(d + 1) t^\alpha + 1}$ (`measureReal_piterbargSup_Ici_gt_eq_standardized`), variance formula (`variance_standardizedPiterbargProcess`), global variance upper bound $1 / (2(d + 1))$ (`variance_standardizedPiterbargProcess_le`), unique global variance maximizer at $t_0 = (1/\sqrt{d + 1})^{2/\alpha}$ (`variance_standardizedPiterbargProcess_max_unique`), and exact Brownian ($\alpha = 1$) tail asymptotic (`lemma_tail_behaviour_pick_const_one`).
- [`Papers/arxiv_2209_13972/TailAsymptotic.lean`](Papers/arxiv_2209_13972/TailAsymptotic.lean):
  - **Lemma 3.1 for all $\alpha \in (0, 2)$ and $d > 0$**: Exact Pickands–Piterbarg tail asymptotic
    $$\mathbb{P}\!\left(\sup_{t \in [0, \infty)} e^{Z_\alpha(t)} > x\right) \sim \frac{\mathcal{H}_\alpha}{\alpha} (d + 1)^{1/\alpha - 1} (\ln x)^{1/\alpha - 1} x^{-1 - d} \quad (x \to \infty)$$
    (`piterbargSup_Ici_tail_isEquivalent`, `lemma_tail_behaviour_pick_const`) and concrete unconditional witness `exists_lemma_tail_behaviour_pick_const_witness`.
- [`Papers/arxiv_2209_13972/TruncationAndSpeed.lean`](Papers/arxiv_2209_13972/TruncationAndSpeed.lean):
  - **Theorem 2.2**: Uniform-in-$\delta \ge 0$ truncation error bound $\mathcal{P}_\alpha^\delta(d, \mathcal{K}) - \mathcal{P}_\alpha^\delta(d, \mathcal{K}; T) \le e^{-\mathcal{C} T^\alpha}$ for all sufficiently large $T$ (`exists_const_truncatedPiterbargConst_sub_le`).
  - **Theorem 2.1**: Speed of convergence $\mathcal{P}_\alpha(d, \mathcal{K}) - \mathcal{P}_\alpha^\delta(d, \mathcal{K}) \le \mathcal{C}\, \delta^{\alpha/2} (-\ln \delta)^{1/2}$ as $\delta \to 0^+$ for $\mathcal{K} \in \{[0, \infty), \mathbb{R}\}$ (`exists_const_piterbargConst_sub_discrete_le`).
  - **Monte Carlo simulation error bound (Section 2)** and concrete unconditional witness (`exists_const_piterbargConst_sub_truncated_le`, `exists_piterbargConst_speed_witness`).

## Formalization Notes

- **Lemma 3.2 logarithmic modulus factor (`speed_of_convergence_piterbarg_01_11_2022.tex:328`, `arXiv:2209.13972v2`)**: The displayed statement of Lemma 3.2 writes $\sqrt{\ln(|\delta / T|)}$ with the absolute value inside the logarithm. Because $\ln(|\delta / T|) < 0$ for $0 < \delta < T$, this square root is undefined in $\mathbb{R}$. Following the paper's own proof (`speed_of_convergence_piterbarg_01_11_2022.tex:343–346`), `Papers.arxiv_2209_13972.exists_const_rpow_integral_fbmModulus_le` and `Papers.arxiv_2209_13972.exists_const_rpow_integral_fbmModulus_le_of_lt_quarter` place the absolute value outside the logarithm, proving the intended bound with $\sqrt{|\ln(\delta / T)|}$.

## Scope & Foundations

- **Results under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)**: All definitions and all main theorems of the paper — **Theorem 2.1**, **Theorem 2.2**, the **Section 2 Monte Carlo truncation error bound**, **Theorem 2.3**, **Lemma 3.2**, and **Lemma 3.1** across all $\alpha \in (0, 2)$ (`Defs`, `BrownianCase`, `FbmModulus`, `TailAndStandardized`, `TailAsymptotic`, `TruncationAndSpeed`) — are proved unconditionally with zero `sorry`s solely under standard Lean axioms, using the formally proved Pickands positivity and Piterbarg variance-peak theorems in `PaperLib.Probability.Gaussian.Extreme.PiterbargVariancePeak` (`ProbabilityTheory.pickands_tendsto_and_pos`, `ProbabilityTheory.piterbarg_sup_tail_of_unique_variance_peak`).
