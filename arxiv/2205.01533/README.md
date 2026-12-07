# Average Age of Information Minimization in Reliable Covert Communication on Time-Varying Channels (`arXiv:2205.01533v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the wireless channel model, log-uniform noise uncertainty radiometer analysis, power-domain non-orthogonal multiple access (PD-NOMA) rate calculus, age of information (AoI) and age of channel variation (AoC) optimization subproblems, and alternating successive convex approximation (SCA) / linear programming (LP) descent properties from Hosseini, Azmi, and Mokari (`arXiv:2205.01533v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

### Summary of Statement Discrepancies

Formal verification against `2022-05-03.tex` (`arXiv:2205.01533v1`) identified three mathematical discrepancies in compiled statements (each accompanied by a machine-checked counterexample on genuine carriers in [`Errata.lean`](Papers/arxiv_2205_01533/Errata.lean) and an amended theorem in [`CovertDetection.lean`](Papers/arxiv_2205_01533/CovertDetection.lean) or [`NomaAoIOptimization.lean`](Papers/arxiv_2205_01533/NomaAoIOptimization.lean)) as well as one minor symbol-notation slip:

1. **Moderate-power regime restriction in Theorem 1 and Appendix A (`2022-05-03.tex:190-191, 350-359`)**:
   - *Source statement*: Theorem 1 states unconditionally (without bounding $p_a h_{aw}$) that Willie's minimum total detection error rate at $\vartheta^* = p_a h_{aw} + \check{\sigma}^2/\mu$ equals $\xi^* = \frac{1}{2\ln(\mu)}\ln\left(\frac{\mu \check{\sigma}^2}{p_a h_{aw} + \check{\sigma}^2/\mu}\right)$, and Eq. (19) lists five intervals assuming $p_a h_{aw} + \check{\sigma}^2/\mu \le \check{\sigma}^2\mu$.
   - *Discrepancy*: When $p_a h_{aw} > \check{\sigma}^2(\mu - \mu^{-1})$, the intervals $[\check{\sigma}^2/\mu, \check{\sigma}^2\mu]$ and $[p_a h_{aw} + \check{\sigma}^2/\mu, p_a h_{aw} + \check{\sigma}^2\mu]$ are disjoint; on the intermediate gap $(\check{\sigma}^2\mu, p_a h_{aw} + \check{\sigma}^2/\mu)$ both $P_{FA}$ and $P_{MD}$ vanish (`willieTotalErrorClosedForm_highPower_zero`), so $\xi(\vartheta^*) = 0$ whereas the paper's formula becomes strictly negative.
   - *Counterexample & repair*: [`erratum_theorem_one_highPower_counterexample`](Papers/arxiv_2205_01533/Errata.lean) exhibits $\sigma_{\mathrm{nom}}^2 = 1$, $\mu = 2$, $p_a = 2$, $h_{aw} = 1$, where `minTotalErrorRatePaperFormula 1 2 2 1 < 0` while `willieTotalErrorClosedForm` is everywhere nonnegative and vanishes at $\vartheta^*$. [`theorem_one_moderate_regime`](Papers/arxiv_2205_01533/CovertDetection.lean) establishes the paper's formula under $0 \le p_a h_{aw} \le \check{\sigma}^2(\mu - \mu^{-1})$ (which holds automatically whenever $\xi^* \ge 1 - \epsilon_w$ with $\epsilon_w < 1$, see [`covertness_constraint_implies_moderate_regime`](Papers/arxiv_2205_01533/CovertDetection.lean)), while [`theorem_one_high_power_regime`](Papers/arxiv_2205_01533/CovertDetection.lean) proves $\xi(\vartheta^*) = 0 = \min_{\vartheta} \xi(\vartheta)$ in the high-power regime.

2. **Power-ordering side condition in SIC rate and AoI ordering (`2022-05-03.tex:224`)**:
   - *Source statement*: Section II.E states unconditionally that if $h_{ai} < h_{aj}$ for $\{i, j\} \subset \mathcal{K}$, then $R_i < R_j$ and consequently $d_j < d_i$.
   - *Discrepancy*: In Eq. (1), $R_k = \log_2(1 + \frac{h_{ak} p_k}{h_{ak}\sum_{l > k} p_l + \sigma^2})$ depends on the allocated powers $p_k$ as well as channel gains; if user $i$ is allocated substantially larger power than user $j$, $R_i > R_j$ can occur despite $h_{ai} < h_{aj}$.
   - *Counterexample & repair*: [`erratum_sic_rate_sorting_counterexample`](Papers/arxiv_2205_01533/Errata.lean) exhibits $K = 2$, $h = (1, 2)$, $p = (10, 1)$, and $\sigma^2 = 1$, giving $h_1 < h_2$ yet $R_2 < R_1$. [`sic_rate_and_aoi_ordering_of_power_le`](Papers/arxiv_2205_01533/NomaAoIOptimization.lean) proves $R_i < R_j$ and $S / (B R_j) < S / (B R_i)$ under the natural NOMA power-ordering condition $0 < p_i \le p_j$ alongside $i < j$ and $0 < h_{ai} \le h_{aj}$.

3. **Distance monotonicity direction of Willie's detection error rate (`2022-05-03.tex:312-313`)**:
   - *Source statement*: Section IV writes that Willie's probability of detection error $\xi^*$ decreases as Willie moves away from the central region to the edge region.
   - *Discrepancy*: Under the path-loss model $h_{aw} = \chi d_{aw}^{-\alpha}$ ($\chi > 0$, $\alpha > 0$), increasing distance $d_{aw}$ strictly decreases $h_{aw}$, which strictly *increases* $\xi^* = \frac{1}{2\ln(\mu)}\ln\left(\frac{\mu \check{\sigma}^2}{p_a h_{aw} + \check{\sigma}^2/\mu}\right)$ (making detection harder for a more distant warden).
   - *Counterexample & repair*: [`erratum_willie_distance_monotonicity_counterexample`](Papers/arxiv_2205_01533/Errata.lean) exhibits $\chi = 1$, $\alpha = 2$, $\check{\sigma}^2 = 1$, $\mu = 2$, $p_a = 1$ at $d_1 = 1 < d_2 = 2$, where $\xi^*(d_1) < \xi^*(d_2)$. [`minTotalErrorRatePaperFormula_strictMono_distance`](Papers/arxiv_2205_01533/CovertDetection.lean) proves strict monotonicity of $\xi^*$ with respect to $d_{aw} > 0$.

4. **Notation note in Theorem 1 and Appendix A (`2022-05-03.tex:191, 359`)**:
   - The display formulas for $\xi^*$ in Theorem 1 (`2022-05-03.tex:191`) and Appendix A (`2022-05-03.tex:359`) print $\sigma_w^2$ in place of the nominal noise variance $\check{\sigma}^2$ used in $\vartheta^* = p_a h_{aw} + \check{\sigma}^2/\mu$ and Eqs. (4), (8), and (9). In [`Defs.lean`](Papers/arxiv_2205_01533/Defs.lean), `minTotalErrorRatePaperFormula` uses the nominal noise variance `σSq₀` ($\check{\sigma}^2$).

## Source & Attribution

- **Title**: *Average Age of Information Minimization in Reliable Covert Communication on Time-Varying Channels*
- **Author(s)**: Shima Salar Hosseini, Paeiz Azmi, Nader Mokari
- **Copyright**: Copyright © 2022 Shima Salar Hosseini, Paeiz Azmi, Nader Mokari (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.01533 (`arXiv:2205.01533v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope & Structure

All declarations live inside `namespace Papers.arxiv_2205_01533` and connect directly to `InformationTheory.NomaChannel.nomaInterfRate` (`PaperLib.InformationTheory.NomaChannel.Basic`) alongside Mathlib's Lebesgue integration and special-function libraries. Section IV Monte Carlo simulation plots (`Fig. 1`–`Fig. 3`) are numerical experiments outside theorem scope, while the analytical monotonicity and regime claims stated in Sections II–IV and Appendix A are formalized in full (including three compiled statement discrepancies documented with machine-checked counterexamples and adjusted formulations in `## Formalization Notes`):

1. **[`Defs.lean`](Papers/arxiv_2205_01533/Defs.lean)** — Sections II–III and Appendix A (Eqs. (1), (4)–(6), (8)–(16), and (18)):
   - Path-loss fading gain (`pathLossChannelGain`), multi-user interference power (`nomaInterferencePower`), achievable PD-NOMA rates in nats (`nomaAchievableRateNat`) and bits/s/Hz (`nomaAchievableRateBits`), and total transmit power (`totalTransmitPower`).
   - Willie's log-uniform noise uncertainty density (`noiseUncertaintyPdf`) and induced Lebesgue-density measure (`noiseUncertaintyMeasure`), false alarm probability (`willieFalseAlarmProb`), miss detection probability (`willieMissDetectionProb`), total detection error rate (`willieTotalErrorRate`), piecewise closed forms (`willieFalseAlarmClosedForm`, `willieMissDetectionClosedForm`, `willieTotalErrorClosedForm`), optimal detection threshold (`optimalDetectionThreshold`), and Theorem 1's minimum error rate formula (`minTotalErrorRatePaperFormula`).
   - Instantaneous and average AoI (`instantaneousAoI`, `averageAoI`), slotted packet count (`slottedPacketCount`), joint feasibility (`IsJointFeasible`), AoI LP subproblem feasibility (`IsAoISubproblemFeasible`), power control subproblem feasibility (`IsPowerSubproblemFeasible`), first-order Taylor rate lower bound (`scaRateLowerBound`), and SCA surrogate feasibility (`IsScaSubproblemFeasible`).

2. **[`CovertDetection.lean`](Papers/arxiv_2205_01533/CovertDetection.lean)** — Section II.B–C, Theorem 1, Appendix A (Eq. (19)), Section III (Eqs. (13d) and (15c)), and Section IV (Fig. 2):
   - Verification that `noiseUncertaintyMeasure` is a probability measure on `ℝ` (`noiseUncertaintyPdf_nonneg`, `noiseUncertaintyPdf_measurable`, `intervalIntegral_noiseUncertaintyPdf`, `isProbabilityMeasure_noiseUncertaintyMeasure`).
   - Measure-theoretic integration establishing `willieFalseAlarmProb_eq_closedForm`, `willieMissDetectionProb_eq_closedForm`, `willieTotalErrorRate_eq_closedForm`, `willieTotalErrorRate_nonneg`, `willieTotalErrorRate_le_two`, and `willieTotalErrorRate_le_one`.
   - Piecewise structure and global minimization (`willieTotalErrorClosedForm_moderate_pieces`, `willieTotalErrorClosedForm_highPower_zero`, `willieTotalErrorRate_anti_left`, `willieTotalErrorRate_strictAnti_left`, `willieTotalErrorRate_mono_right`, `willieTotalErrorRate_strictMono_right`), proving **Theorem 1** across both the moderate-power regime (`theorem_one_moderate_regime`) and the high-power regime (`theorem_one_high_power_regime`).
   - Exact equivalence between the covertness constraint `1 - ε_w ≤ ξ*` and the closed-form power cap `p_a ≤ (σ̌² / h_{aw}) (μ^{2 ε_w - 1} - μ^{-1})` (`covertness_constraint_iff_power_le`, `covertness_constraint_implies_moderate_regime`), strict anti-monotonicity of `ξ*` in transmit power (`minTotalErrorRatePaperFormula_strictAnti_power`), and strict monotonicity of `ξ*` in Alice–Willie distance (`minTotalErrorRatePaperFormula_strictMono_distance`).

3. **[`NomaAoIOptimization.lean`](Papers/arxiv_2205_01533/NomaAoIOptimization.lean)** — Sections II.A, II.D–E, III.A–B, and IV (Fig. 1):
   - Conversion between nat and bit rates (`nomaAchievableRateNat_eq_log_mul_bits`), equivalence with `InformationTheory.NomaChannel.nomaInterfRate` (`nomaAchievableRateBits_eq_nomaInterfRate`), rate bounds (`nomaAchievableRateBits_nonneg`, `nomaAchievableRateBits_pos`, `nomaAchievableRateBits_le_singleUserBound`), repaired SIC rate and AoI ordering (`sic_rate_and_aoi_ordering_of_power_le`), and strict rate degradation under user addition (`nomaAchievableRateBits_addUser_strictAnti`).
   - Exact closed-form solution `optimalAoIDelay` for the AoI LP subproblem (`aoiSubproblem_feasible_iff`, `aoiSubproblem_optimal_delay`).
   - Difference-of-concave decomposition (`nomaAchievableRateBits_eq_sub_logb`), global lower-bound property of the first-order Taylor SCA surrogate (`scaRateLowerBound_self`, `scaRateLowerBound_le_nomaAchievableRateBits`), and inner-approximation soundness (`isPowerSubproblemFeasible_of_isScaSubproblemFeasible`, `isScaSubproblemFeasible_self`).
   - Feasibility preservation and monotone average-AoI descent for one alternating SCA + LP iteration (`alternating_step_feasible_and_monotone`), information-theoretic AoI lower bound (`jointProblem_averageAoI_lowerBound`), and a concrete intended-domain non-vacuity witness (`jointProblem_nonempty_intended_domain`).

4. **[`Errata.lean`](Papers/arxiv_2205_01533/Errata.lean)** — Machine-checked counterexamples on genuine carriers for the three compiled statement discrepancies in `arXiv:2205.01533v1` (`erratum_theorem_one_highPower_counterexample`, `erratum_sic_rate_sorting_counterexample`, `erratum_willie_distance_monotonicity_counterexample`).

5. **[`../arxiv_2205_01533.lean`](Papers/arxiv_2205_01533/)** — Root re-export module `Papers.arxiv_2205_01533`.
