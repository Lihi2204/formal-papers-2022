# Status Update Control and Analysis under Two-Way Delay (`arXiv:2208.06177v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical statement and proof discrepancies encountered while formalizing `arXiv:2208.06177v2` (*"Status Update Control and Analysis under Two-Way Delay"* by Mohammad Moltafet, Markus Leinonen, Marian Codreanu, and Roy D. Yates, compiled `main.tex`), together with formal counterexamples and adjusted formulations verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Missing `μ < 1 / 2` Guard in Corollary 2 (`Z_W_1&1_Packet`)

- **Compiled location**: Section V-C, Corollary 2 (`Z_W_1&1_Packet`, `main.tex`, lines 943–948).
- **Compiled statement**: In the `1-Packet` system with `1`-shifted geometric service rates `0 < μ ≤ 1` and `0 < γ ≤ 1`, setting a waiting threshold `β ≥ 2` in `Z_i(Y_{i-1}) = (β - Y_{i-1})^+` outperforms zero-wait (`β = 1`) whenever
  `μ ≤ (-γ + √(γ^2 + 2γ)) / 2` or `γ ≥ 2 μ^2 / (1 - 2 μ)`.
- **Note**: Comparing `waitOneAvgAoI μ γ 2` against `zwOneAvgAoI μ γ` yields the quadratic inequality `2 μ^2 + 2 γ μ - γ ≤ 0`, equivalently `2 μ^2 ≤ γ (1 - 2 μ)`. Dividing both sides by `1 - 2 μ` preserves the inequality direction only when `1 - 2 μ > 0`, i.e., `μ < 1 / 2`. When `μ > 1 / 2`, we have `1 - 2 μ < 0`, so `2 μ^2 / (1 - 2 μ) < 0 < γ` is satisfied automatically for every `γ ∈ (0, 1]`, whereas `2 μ^2 + 2 γ μ - γ > 0` holds for every `μ > (√3 - 1) / 2 ≈ 0.366` (as noted immediately after Corollary 2 in `main.tex`, line 949). At `μ = 1 / 2`, the denominator `1 - 2 μ` is zero.
- **Formal counterexample**: `Papers.arxiv_2208_06177.waitOne_unguarded_second_disjunct_counterexample` (`Papers/arxiv-2208.06177/WaitOneOptimality.lean`) proves that `(μ, γ) = (3 / 5, 1 / 2)` is a valid nontrivial rate pair (`IsNontrivialRatePair (3 / 5) (1 / 2)`) satisfying `(1 / 2 : ℝ) ≥ 2 * (3 / 5)^2 / (1 - 2 * (3 / 5))`, yet `zwOneAvgAoI (3 / 5) (1 / 2) < waitOneAvgAoI (3 / 5) (1 / 2) β` for every integer threshold `β ≥ 2`. In addition, `Papers.arxiv_2208_06177.zwOneAvgAoI_lt_waitOneAvgAoI_of_sqrt_three_sub_one_div_two_lt` proves that whenever `(√3 - 1) / 2 < μ ≤ 1` and `0 < γ ≤ 1`, zero-wait (`β = 1`) strictly beats every `β ≥ 2`.
- **Formalization**: Guarding the second disjunct with `μ < 1 / 2` gives
  `μ ≤ (-γ + √(γ^2 + 2γ)) / 2 ∨ (μ < 1 / 2 ∧ 2 μ^2 / (1 - 2 μ) ≤ γ)`,
  which is equivalent to `waitOneAvgAoI μ γ 2 ≤ zwOneAvgAoI μ γ` and implies the existence of a global minimizer `β* ∈ {2, ..., β^max}` over all `β ≥ 1` (`Papers.arxiv_2208_06177.waitOneAvgAoI_two_le_zwOneAvgAoI_of_repaired` and `waitOneAvgAoI_two_lt_zwOneAvgAoI_of_repaired_strict`).

---

### 2. Unichain Claim for Arbitrary Deterministic Policies in Lemma 1 and Theorem 1 Proofs

- **Compiled location**: Section IV-A, proofs of Lemma 1 (`W_acc_con_1`, `main.tex`, lines 501–503) and Theorem 1 (`RVI_conver`, `main.tex`, lines 544–546).
- **Compiled argument**: Both proofs assert that under *every* deterministic policy in `Π_{1-Packet}`: (I) for `γ ≠ 1` and `0 < μ ≤ 1`, `(barΔ, 1, 0, ★)` is accessible from all states, and (II) for `γ = 1` and `0 < μ < 1`, `(barΔ, 0, 1, barΔ)` is accessible from all states, concluding that *every* deterministic policy induces a unichain Markov chain.
- **Note**: Neither accessibility claim nor the unichain property holds for arbitrary deterministic policies in `Π_{1-Packet}`:
  1. Under the admissible always-idle deterministic rule `d(s) = false`, the empty-system states `{ (δ, 0, 0, ★) }` form a closed set, so neither `(barΔ, 1, 0, ★)` nor `(barΔ, 0, 1, barΔ)` is reachable from `(1, 0, 0, ★)` for any `barΔ ≥ 2`.
  2. For `barΔ = 2`, `μ = 1`, and `γ = 1 / 2`, the admissible deterministic threshold rule `d(s) = (s.canSend ∧ s.aoi = 1)` induces two disjoint closed communicating classes—the absorbing singleton `{(2, 0, 0, ★)}` and the 3-state cycle `{(1, 0, 0, ★), (2, 1, 0, ★), (2, 0, 1, 0)}`—and therefore does not induce a unichain Markov chain.
  (The theorem statements of Lemma 1 and Theorem 1 themselves remain true.)
- **Formal counterexamples & repair**:
  - `Papers.arxiv_2208_06177.onePacket_alwaysIdle_not_reaches_ctrl_and_samp` and `Papers.arxiv_2208_06177.onePacket_thresholdOne_not_isUnichain` (`Papers/arxiv-2208.06177/OnePacketControl.lean`) establish both counterexamples.
  - Weak accessibility (`isWeaklyAccessibleMDP_onePacketKernel`) is proved directly using the stationary randomized uniform policy `uniformPolicyMatrix`, under which all states communicate with `(1, 0, 0, ★)`. Global RVI convergence (`tendsto_rvi_onePacketKernel`) is proved via `ProbabilityTheory.tendsto_rviValueIter_of_bellmanGreedy_unichain` by showing that every *Bellman-greedy* deterministic policy (rather than an arbitrary deterministic policy) is unichain and has a self-loop in its unique closed class.

---

### 3. Recurrence of `(barΔ, 1, 1, 0, 0, ★, ★)` and Unichain Claim in Section IV-B

- **Compiled location**: Section IV-B.2, `main.tex`, lines 665–670.
- **Compiled argument**: Analogously to Lemma 1, Section IV-B states that in the `2-Packet` MDP for `γ ≠ 1` and `0 < μ ≤ 1`, `(barΔ, 1, 1, 0, 0, ★, ★)` is a recurrent state (and inherits the unichain-for-all-deterministic-policies argument from Lemma 1).
- **Note**:
  1. As in the `1-Packet` MDP, arbitrary admissible deterministic policies in `Π_{2-Packet}` need not reach `(barΔ, 1, 1, 0, 0, ★, ★)` or `(barΔ, 0, 0, 1, 1, barΔ, barΔ)` and need not induce a unichain Markov chain.
  2. Even for *Bellman-optimal* deterministic policies with `0 < γ < 1`, Section VI (`main.tex`, line 1085) itself notes that an optimal policy can choose `a = false` (stay idle) in every state `(δ, 0, 1, 0, 0, ★, ★)`. Under any policy satisfying `d(δ, 0, 1, 0, 0, ★, ★) = false` for all `δ`, the set of states with `e_b = 0` is closed (`twoPacketCtrlFull` can only be entered from `(δ, 0, 1, 0, 0, ★, ★)` under `a = true` or from `twoPacketCtrlFull` itself), while `(barΔ, 1, 1, 0, 0, ★, ★)` exits with probability `γ > 0` per step to `(barΔ, 0, 1, 0, 1, ★, 0)`. Thus `(barΔ, 1, 1, 0, 0, ★, ★)` is transient and belongs to no closed communicating class.
- **Formal counterexamples & repair**:
  - `Papers.arxiv_2208_06177.twoPacket_alwaysIdle_not_reaches_ctrlFull_and_sampFull`, `Papers.arxiv_2208_06177.twoPacket_thresholdOne_not_isUnichain`, and `Papers.arxiv_2208_06177.twoPacketCtrlFull_not_recurrent_of_ctrlOnly_false` (`Papers/arxiv-2208.06177/TwoPacketEmbedding.lean`) formalize these counterexamples, and `Papers.arxiv_2208_06177.exists_optimalRule_twoPacketCtrlOnly_false` (`Papers/arxiv-2208.06177/TwoPacketControl.lean`) constructs an admissible Bellman-optimal rule satisfying `d(δ, 0, 1, 0, 0, ★, ★) = false`.
  - Weak accessibility (`isWeaklyAccessibleMDP_twoPacketKernel`) and RVI convergence (`tendsto_rvi_twoPacketKernel`) hold via `uniformPolicyMatrix` and Bellman-greedy unichain/aperiodicity with recurrent states `(barΔ, 0, 0, 0, 1, ★, barΔ)` (when `μ < 1` and `d` idles there) or `(barΔ, 0, 0, 1, 1, barΔ, barΔ)` (when `μ = 1` or `d` transmits there).

## Source & Attribution

- **Title**: *Status Update Control and Analysis under Two-Way Delay*
- **Author(s)**: Mohammad Moltafet, Markus Leinonen, Marian Codreanu, Roy D. Yates
- **Copyright**: Copyright © 2022 Mohammad Moltafet, Markus Leinonen, Marian Codreanu, Roy D. Yates (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.06177 (`arXiv:2208.06177v2`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers `arXiv:2208.06177v2` (compiled `main.tex` up to `\end{document}`) **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`s.

- **Formalized content (Sections I–VI and Appendices A–F)**:
  - Sample-path Age of Information (AoI) evolution, polygon and trapezoid decompositions, ergodic renewal-reward average AoI formula, `1`-shifted geometric service laws on an infinite product probability space, and the age-clipping operator `[ξ]^{\barΔ} = \min(\xi + 1, \barΔ)` (Section III, Eqs. 1–8).
  - `1-Packet` finite-state MDP formulation `(PI)`, weak accessibility (Lemma 1), average-cost Bellman optimality equation, Relative Value Iteration (RVI) convergence (Algorithm 1 & Theorem 1), and source-proof counterexamples (Section IV-A, Eqs. 9a–11).
  - `2-Packet` finite-state MDP formulation `(PII)` on the 7-tuple state space, transition kernel, admissible policy classes, state-aware policy remark (Remark 1), weak accessibility, Bellman optimality equation, idling optimality at `(δ, 0, 1, 0, 0, ★, ★)`, RVI convergence, `1-Packet`-to-`2-Packet` policy embedding and optimality dominance `\underline{J}^* \le J^*`, and source-proof counterexamples (Section IV-B & Section VI, Eqs. 12–15).
  - Closed-form average AoI analysis of the `Zero-Wait-1` (`\mathrm{ZW}_1`) policy (Section V-A, Theorem 2).
  - Lindley recursion sample-path analysis, two-step busy-event partition (Lemma 6), closed-form average AoI of the `Zero-Wait-2` (`\mathrm{ZW}_2`) policy (Theorem 3), and comparison with `\mathrm{ZW}_1` (Corollary 1) including universal dominance for `\mu \ge \sqrt{2}/2` (Section V-B & Appendices A–B).
  - Threshold waiting policy `Wait-1` (`\mathrm{W}_1`) finite-series moment identities (Lemmas 2–4), closed-form average AoI (Theorem 4), optimal threshold upper bound `\beta^{\max}` (Lemma 5 & Eq. 23), threshold structure (Remark 2), repaired waiting optimality criterion (Corollary 2 with the missing `\mu < 1/2` guard), counterexample at `(\mu, \gamma) = (3/5, 1/2)`, and universal impossibility above `(\sqrt{3} - 1)/2` (Section V-C & Appendices C–F).
- **Non-theorem simulation figures (Section VII)**: Section VII presents numerical evaluation plots (Figs. 7–13) illustrating the analytical formulas proved in Sections IV–VI and contains no additional mathematical theorems or definitions.

## Module Map

### Reusable Foundation (`PaperLib`)

- `PaperLib.Probability.Decision.MarkovDecisionProcess.RelativeValueIteration`: Finite-state weakly accessible MDPs (`ProbabilityTheory.IsWeaklyAccessibleMDP`), existence and optimality of average-cost Bellman solutions (`ProbabilityTheory.IsWeaklyAccessibleMDP.exists_isAvgBellmanSol`, `le_limsup_cesaro_mdpStrategy_of_isAvgBellmanSol`, `limsup_cesaro_deterministic_eq_of_isAvgBellmanSol`), lagged-reference Relative Value Iteration (`ProbabilityTheory.rviValueIter`), and global convergence under Bellman-greedy unichain and closed-class aperiodicity hypotheses (`ProbabilityTheory.tendsto_rviValueIter_of_bellmanGreedy_unichain`, `ProbabilityTheory.tendsto_rviValueIter_of_isUnichainMDP`).

### Paper Modules (`Papers.arxiv_2208_06177`)

- `Papers.arxiv_2208_06177` (`Papers/arxiv-2208.06177.lean`): Root module exporting all paper formalization leaves.
- `Papers.arxiv_2208_06177.Defs`: Sample-path AoI dynamics, geometric service distributions, and `ageLimit` (Section III).
- `Papers.arxiv_2208_06177.OnePacketControl`: `1-Packet` MDP, weak accessibility, Bellman optimality, RVI convergence, and Section IV-A counterexamples (Section IV-A).
- `Papers.arxiv_2208_06177.TwoPacketMDP`: `2-Packet` 7-tuple state space, transition kernel, admissibility, and reachability primitives (Section IV-B).
- `Papers.arxiv_2208_06177.TwoPacketControl`: `2-Packet` weak accessibility, Bellman optimality, idling at `twoPacketCtrlOnly`, and RVI convergence (Section IV-B & Section VI).
- `Papers.arxiv_2208_06177.TwoPacketEmbedding`: `1-Packet`-to-`2-Packet` policy embedding, `\underline{J}^* \le J^*`, and Section IV-B counterexamples (Section IV-B & Section VI).
- `Papers.arxiv_2208_06177.ZeroWaitOne`: Closed-form `\mathrm{ZW}_1` average AoI (Section V-A).
- `Papers.arxiv_2208_06177.ZeroWaitTwo`: Pipelined `\mathrm{ZW}_2` schedule, busy-event partition, closed-form average AoI, and `\mathrm{ZW}_2` vs. `\mathrm{ZW}_1` comparison (Section V-B & Appendices A–B).
- `Papers.arxiv_2208_06177.WaitOne`: Threshold waiting policy `\mathrm{W}_1` moment identities and closed-form average AoI (Section V-C & Appendices C–E).
- `Papers.arxiv_2208_06177.WaitOneOptimality`: Optimal threshold bound, amended Corollary 2, counterexample at `(3/5, 1/2)`, and impossibility above `(\sqrt{3} - 1)/2` (Section V-C & Appendix F).

## Source-to-Lean Correspondence

| Compiled Source Item (`main.tex`) | Lean 4 Declaration(s) |
|:--- |:--- |
| Section III, Eqs. (1)–(7) (`mnb00`, `eq_age_evo`, `oointr`, `oointr01`, `oointr02`, `QplusDefn`, `A_AoI_Main`) | `IsValidUpdateSchedule`, `latestPacket`, `discreteAoI`, `discreteAoI_evolution`, `timeAvgAoI`, `timeAvgAoI_eq_polygon_decomp`, `timeAvgAoI_eq_trapezoid_decomp`, `trapQ`, `trapQ_eq`, `ergodicAvgAoI`, `tendsto_timeAvgAoI_of_ergodic` |
| Section III, Geometric service & Eq. (8) | `IsServiceRate`, `IsNontrivialRatePair`, `geomServiceMeasure`, `ServiceOmega`, `reqServ`, `updServ`, `ageLimit` |
| Section IV-A, `(PI)` & Eqs. (9a)–(11) (`MDP1`, `BertPro421`) | `OnePacketState`, `onePacketKernel`, `onePacketAvgAoI_eq_limsup_cost`, `onePacketOptimalAvgAoI_isLeast` |
| Section IV-A, Definition 1 & Lemma 1 (`W_acc_con_1`) | `ProbabilityTheory.IsWeaklyAccessibleMDP`, `isWeaklyAccessibleMDP_onePacketKernel` |
| Section IV-A, Algorithm 1 (`RVI_algo`) & Theorem 1 (`RVI_conver`) | `ProbabilityTheory.rviValueIter`, `tendsto_rvi_onePacketKernel` |
| Section IV-B, Remark 1 (`remark_state_aware`) & `\underline{J}^* \le J^*` | `embed1P2P`, `lift1P2PStrategy`, `twoPacketAvgAoI_lift1P2PStrategy`, `twoPacketOptimalAvgAoI_le_onePacketOptimalAvgAoI` |
| Section IV-B & VI, `(PII)` & Eqs. (13a)–(15) (`MDP2`, `B_Eq_2`, `main.tex:1085`) | `TwoPacketState`, `twoPacketRawKernel`, `twoPacketKernel`, `twoPacketAvgAoI_eq_limsup_cost`, `isWeaklyAccessibleMDP_twoPacketKernel`, `twoPacketOptimalAvgAoI_isLeast`, `twoPacketQ_ctrlOnly_false_le_true`, `exists_optimalRule_twoPacketCtrlOnly_false`, `tendsto_rvi_twoPacketKernel` |
| Section V-A, Theorem 2 (`Age_Zero-W-1`, `ZW1exp`) | `tSampZW1`, `tSinkZW1`, `zwOneAvgAoI`, `tendsto_timeAvgAoI_zwOne` |
| Section V-B & App. A–B, Lemma 6 (`ZW2-XB-props`), Theorem 3 (`thm:ZW2`), Corollary 1 (`Z_W_2&Z_W_1`, `Compa_W1_W2`) | `tSampZW2`, `tSinkZW2`, `zwTwoBusyEvent`, `zwTwoBusyProb`, `condExp_reqServ_zwTwoBusyEvent`, `zwTwoAvgAoI`, `tendsto_timeAvgAoI_zwTwo`, `zwTwoAvgAoI_le_zwOneAvgAoI_iff`, `zwTwoAvgAoI_le_zwOneAvgAoI_of_sqrt_two_div_two_le` |
| Section V-C & App. C–E, Lemmas 2–4 (`lemma_EZ`, `lemma_EZY`, `lemma_EZ2`), Theorem 4 (`Age_Wait-1`, `eq_Wait1_beta`) | `tSampWait1`, `tSinkWait1`, `waitOneThreshold`, `integral_waitOneWait`, `integral_waitOneWait_mul_updServ`, `integral_waitOneWait_sq`, `waitOneAvgAoI`, `tendsto_timeAvgAoI_waitOne` |
| Section V-C & App. F, Lemma 5 (`lemma_beta_bound`, Eq. 23), Remark 2 (`remark_beta_policy`), Corollary 2 (`Z_W_1&1_Packet`) | `waitOneBetaMax`, `exists_min_waitOneAvgAoI_Icc`, `waitOneBetaMax_le`, `waitOneAvgAoI_two_le_zwOneAvgAoI_of_repaired`, `zwOneAvgAoI_lt_waitOneAvgAoI_of_sqrt_three_sub_one_div_two_lt`, `waitOne_unguarded_second_disjunct_counterexample` |

See `## Formalization Notes` for details of the three statement/proof discrepancies identified during formalization and their formal counterexamples and repairs.
