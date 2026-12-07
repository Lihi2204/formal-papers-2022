# Real Quantum Amplitude Estimation (`arXiv:2204.13641`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical results of *Real Quantum Amplitude Estimation* by Alberto Manzano, Daniele Musso, and Álvaro Leitao (`arXiv:2204.13641`). All theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.

## Source & Attribution

- **Title**: *Real Quantum Amplitude Estimation*
- **Author(s)**: Alberto Manzano, Daniele Musso, Álvaro Leitao
- **Copyright**: Copyright © 2022 Alberto Manzano, Daniele Musso, Álvaro Leitao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.13641 (`arXiv:2204.13641v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Upstream Reuse

This package formalizes every mathematical definition, construction, proposition, and theorem in `main.tex`:

- **Section 2 (`sec:algorithm`)**: Shifted Hilbert-space quantum oracles (`eq:shi_def`), angle representation (`main.tex:210`), polarization sign identity (`ide`), Grover operator (`groove`), exact Grover rotation (`main.tex:349–351`), and the Section 2.1–2.2 interval update maps (`eq:first_amplitude_bounds`, `eq:next_k`, `pmaxmin`, `eqn:following_amplitude_bounds`).
- **Section 3 (`sec:configuration_properties`, `alg:RQAE`, `the:properties`) & Appendix A (`sec:proof`)**: Static RQAE parameter configuration (`eq:number_shots`–`eq:max_iterations`), stochastic finite-`PMF` execution of Algorithm 1, all six propositions of Theorem 3.1 (`eq:precision_bound`, `eq:amplification_policy_bound`, `eq:depth_bound`, `eq:max_iterations_bound`, `eq:master_equation`, `eq:oracle_bound`), the total `A`/`A†` oracle call bound (`main.tex:1198`), and the Section 3.2 `q = 20` minimum-exponent remark (`qset`, `main.tex:948–952`). (Section 3.2's Atos QLM empirical simulation plots in Figures 5–6 are numerical experiments rather than mathematical theorems.)
- **Appendix B (`sec:shift`, `main.tex:1205–1235`)**: Exact construction and amplitude verification of the shifted-state quantum circuit `(H ⊗ I)(c̄ ⊗ R_y(θ))(c ⊗ G)(H ⊗ I)` producing `(a + cos θ)/2` and `(-a + cos θ)/2` simultaneously.
- **Appendix C (`sec:probability_vs_amplitude`, `main.tex:1239–1266`)**: All four sign cases and a unified theorem converting amplitude confidence intervals of width `≤ 2ε` into probability confidence intervals of width `≤ 2ε` when `|a_min|, |a_max| ≤ 1/2`.

Key upstream dependencies reused directly:

- `Mathlib.Analysis.InnerProductSpace.Projection.Reflection` (`Submodule.reflection`) for quantum state reflections and the Grover operator.
- `CslibFrontier.Foundations.Quantum.Measurement` (`Cslib.Quantum.ket`, `Cslib.Quantum.measureProb`) and `CslibFrontier.Computability.Circuit.Quantum.Basic` (`Cslib.Quantum.unitaryEquiv`, `Cslib.Quantum.Gate.hadamardMatrix`) for Born-rule measurement and the Appendix B shifted-state circuit.
- `CslibFrontier.Probability.Product` (`Cslib.Probability.PMF.pi`), `CslibFrontier.Probability.Concentration` (`Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_card_mul`, `Cslib.Probability.PMF.pi_abs_sum_div_sub_sum_mul_ge_le`), and `CslibFrontier.Probability.PMF.Event` for independent shot distributions and Hoeffding concentration bounds.

## Module Overview

- `Papers/arxiv_2204_13641/QuantumOracle.lean` — Reflections, Grover operator, `ShiftedOracle`, Born-rule measurement bridge, concrete single-qubit oracle `qubitShiftedOracle`, and Appendix B shifted-state circuit `shiftedStateCircuit`.
- `Papers/arxiv_2204_13641/Defs.lean` — Static RQAE parameters, `IntervalState`, `RQAEState`, update equations, and finite-`PMF` execution model `rqaePMF` of Algorithm 1.
- `Papers/arxiv_2204_13641/Bounds.lean` — Trigonometric inequalities (`dise1`, `target_bou`), loop invariant `ValidTrace`, deterministic termination, and Theorem 3.1 items 1–4 and 6 (including `N_oracle^A` and `eq:qset`).
- `Papers/arxiv_2204_13641/Correctness.lean` — Hoeffding bounds, adaptive `PMF.bind` union-bound proof of Theorem 3.1 item 5, unified `theorem_properties`, Appendix C, joint non-vacuity witness, and formalization-note counterexamples.
- `Papers/arxiv_2204_13641.lean` — Root umbrella re-exporting all submodules under `namespace Papers.arxiv_2204_13641`.

## Main Source-to-Lean Map

| Source reference (`main.tex`) | Lean declaration (`Papers.arxiv_2204_13641.*`) |
| :--- | :--- |
| Section 2, eq. `eq:shi_def` (`main.tex:178–212`) | `ShiftedOracle`, `ShiftedOracle.oracle_zeroState_angle` |
| Section 2.1, eq. `ide` (`main.tex:233`) | `sign_amplitude_identity` |
| Section 2.1, eq. `eq:first_amplitude_bounds` (`main.tex:243–248`) | `firstStep`, `firstStep_mem_Icc_of_err_le` |
| Section 2.2, eq. `groove` (`main.tex:337–352`) | `stateReflection`, `groverOp`, `groverOp_iterate_apply`, `ShiftedOracle.measureProb_grover_iterate` |
| Section 2.2, eqs. `eq:next_k`, `pmaxmin`, `eqn:following_amplitude_bounds` (`main.tex:355–387`) | `nextKUncapped`, `nextK`, `pMax`, `pMin`, `thetaMax`, `thetaMin`, `followingStep` |
| Section 3, Algorithm 1 (`alg:RQAE`, `main.tex:422–472`) | `epsP`, `b1`, `maxIter`, `gammaStep`, `numShots`, `epsPStep`, `kMax`, `rqaePMF` |
| Theorem 3.1 (`the:properties`, `main.tex:477–524`) | `theorem_properties` |
| Theorem 3.1 item 1 / Appendix A.1 (`eq:precision_bound`, `main.tex:500, 983–997`) | `epsPStep_le_epsP` |
| Theorem 3.1 item 2 / Appendix A.2 (`eq:amplification_policy_bound`, `dise1`, `main.tex:504, 1000–1082`) | `amplified_angle_error_le`, `ratio_uncapped_ge_q`, `rqaePMF_preFinal_ratio_ge_q` |
| Theorem 3.1 item 3 / Appendix A.3 (`eq:depth_bound`, `main.tex:508, 1083–1093`) | `followingStep_kMax_epsA_le`, `rqaePMF_lastK_le_kMax` |
| Theorem 3.1 item 4 / Appendix A.4 (`eq:max_iterations_bound`, `main.tex:512, 1094–1123`) | `rqaePMF_terminated`, `rqaePMF_iter_lt_maxIter` |
| Theorem 3.1 item 5 / Appendix A.5 (`eq:master_equation`, `eq:initial_problem`, `main.tex:185, 516, 1124–1133`) | `rqaePMF_correctness`, `rqaePMF_amplitude_error_prob_lt` |
| Theorem 3.1 item 6 / Appendix A.6 (`eq:oracle_bound`, `main.tex:521, 1135–1204`) | `rqaePMF_groverCalls_lt_oracleBound`, `rqaePMF_oracleCalls_lt_oracleABound` |
| Section 3.2, eq. `qset` (`main.tex:948–952`) | `min_k2_of_q_eq_20` |
| Appendix B (`sec:shift`, `main.tex:1205–1235`) | `ryMatrix`, `auxHadamard`, `ctrlUnitary`, `antiCtrlUnitary`, `shiftedStateCircuit`, `shiftedStateCircuit_apply_false_zero`, `shiftedStateCircuit_apply_true_zero`, `shiftedStateCircuit_ry_measureProb` |
| Appendix C (`sec:probability_vs_amplitude`, `main.tex:1239–1266`) | `prob_bounds_case1`–`prob_bounds_case4`, `prob_bounds_of_amplitude_bounds` |
| Joint non-vacuity witness | `nonvacuity_theorem_properties` |

## Formalization Notes

All six items of Theorem 3.1 (`the:properties`, `arXiv:2204.13641`) hold unconditionally under the paper's natural standing parameter assumptions (`1 < q`, `0 < ε ≤ 1/2`, `0 < γ < 1`, `|a| + b₁(q) ≤ 1`) together with the three minor statement clarifications below, each verified by a compiling witness under standard Lean axioms:

1. **Precision threshold for `T(q, ε) > 1` (`main.tex:494, 510–513`, `eq:max_iterations_bound`)**: Theorem 3.1 does not state an explicit upper bound relating `ε` to `q`. Because Algorithm 1 always performs at least `I ≥ 1` iteration, `T(q, ε) > I` requires `1 < T(q, ε)`, which is equivalent to `arcsin (2 ε) < q π / (2 (q + 2))` (`maxIter_gt_one_iff`). For example, at `q = 2` and `ε = √3 / 4 ∈ (0, 1/2)`, we prove `maxIter 2 (√3 / 4) < 1` (`Papers.arxiv_2204_13641.counterexample_maxIter_lt_one`). Under the sharp hypothesis `1 < maxIter q ε`, all six items of Theorem 3.1 hold.
2. **Capped final amplification ratio (`main.tex:456–458, 503–505, 947–952`, `eq:amplification_policy_bound`)**: Algorithm 1 caps the Grover exponent at `k ≤ k_I^max`. While the uncapped exponent of `eq:next_k` always satisfies `q_i^uncapped ≥ q` (`ratio_uncapped_ge_q`), and every pre-final step `idx + 2 < I` of Algorithm 1 is uncapped and satisfies `q_i ≥ q` (`rqaePMF_preFinal_ratio_ge_q` — which is all that Propositions 4 and 6 use), the final step `i = I - 1` can have a capped ratio strictly below `q`, precisely in the capped regime discussed in Section 3.2 (`main.tex:947–952`). We verify this at `q = 20`, `ε = sin (π / 220) / 2`, where `k_I^max = 2` forces `(2 k₂ + 1) / (2 k₁ + 1) ≤ 5 < 20` (`Papers.arxiv_2204_13641.counterexample_capped_ratio_lt_q`).
3. **Closed vs. open interval boundary in `eq:master_equation` (`main.tex:516` vs. `main.tex:1127`)**: Theorem 3.1 item 5 writes an open interval `(a_I^min, a_I^max)`, whereas the proof in Appendix A.5 (`main.tex:1127`) uses the closed interval `[a_I^min, a_I^max]`. When `a = a_{i-1}^min` (so the shifted probability is `0`) and empirical sampling observes `p̂ = 0`, clamping yields `a_i^min = a`, so `a ∈ [a_i^min, a_i^max]` holds while `a ∉ (a_i^min, a_i^max)` (`Papers.arxiv_2204_13641.counterexample_open_interval_endpoint`). Our formalization proves the closed-interval bound `ℙ[a ∉ [a_I^min, a_I^max]] < γ` (`rqaePMF_correctness`) and the midpoint bound `ℙ[|a - a_I| > ε] < γ` (`rqaePMF_amplitude_error_prob_lt`).
4. **First-iteration Hoeffding concentration (`main.tex:233–250, 991, 1126–1133`)**: Using the signed single-shot indicator `1_{b_sum} - 1_{b_diff} ∈ [-1, 1]` at deviation `2 ε₁^p` gives the exact exponent `-2 N₁ (ε₁^p)²` (`firstShot_empDiff_hoeffding`), establishing failure probability `≤ γ₁ = γ / T` for iteration 1 for both independent measurements of `|ψ₁⟩_±` (`firstShotPMF`) and simultaneous Hadamard-test measurements (Appendix B).
