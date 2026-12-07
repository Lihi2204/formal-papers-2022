# Line Search for an Oblivious Moving Target (`arXiv:2211.03686`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jared Coleman, Evangelos Kranakis, Danny Krizanc, and Oscar Morales-Ponce,
*Line Search for an Oblivious Moving Target* (`arXiv:2211.03686`), proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Line Search for an Oblivious Moving Target*
- **Author(s)**: Jared Coleman, Evangelos Kranakis, Danny Krizanc, Oscar Morales-Ponce
- **Copyright**: \Copyright{Jared Coleman and Evangelos Kranakis and Danny Krizanc and Oscar Morales Ponce}
- **Source**: https://arxiv.org/abs/2211.03686 (`arXiv:2211.03686v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

A single autonomous robot starts at the origin on the real line and moves along a 1-Lipschitz
trajectory (`RobotTrajectory`: `pos 0 = 0`, `LipschitzOnWith 1 pos (Set.Ici 0)`). An oblivious
target starts on an unknown side (`Side.right` or `Side.left`) at initial distance `d ≥ 1` and
moves at constant speed `v > 0` either away from the origin (`v < 1`) or toward (and past) the
origin. Competitive ratios are formalized in `ℝ≥0∞` as the supremum over unknown target parameters
of `meetingTime X T / optimalTime T`, where `optimalTime T` is proved equal to `d / (1 - v)` in
the `Away` model and `d / (1 + v)` in the `Toward` model.

## Module Structure and Results

| Module | Source section | Main definitions and theorems |
| :--- | :--- | :--- |
| `Defs.lean` | §1.1 (`sec:notation`) | `Side`, `Movement`, `Target`, `RobotTrajectory`, `waitingTrajectory`, `IsContracting`, `meetingTime`, `optimalTime`, `instanceRatio`, `crFullKnowledgeAway`, `crFullKnowledgeToward`, `crNoDistanceAway`, `crNoDistanceToward`, `crNoSpeedToward`, `oneTurnTrajectory`, `alternatingTrajectory`, `optimalTime_awayTarget`, `optimalTime_towardTarget` |
| `FullKnowledge.lean` | §2 (`sec:full_knowledge`) | Algorithm 1 (`fullKnowledgeAwayAlg`), Theorem 1 (`fullKnowledgeAwayAlg_cr_eq`, `fullKnowledgeAway_optimal_cr`), Algorithm 2 (`fullKnowledgeTowardAlg`), Theorem 2 (`fullKnowledgeTowardAlg_cr_le`), Theorem 3 (`fullKnowledgeToward_cr_ge_of_lt_one`, `fullKnowledgeTowardAlg_optimal`), Theorem 4 (`waitingTrajectory_optimal_of_one_le`), Remark 1 (`waitingTrajectory_crNoDistanceToward`), §4.1 speed-bound observation (`fullKnowledgeAwayAlg_of_speed_upper_bound`) |
| `NoDistance.lean` | §3 (`sec:no_dist`) | Algorithm 3 (`zigZagAlg`), Algorithm 4 (`noDistanceTowardAlg`), Theorem 5 / Alpern–Gal (`zigZagAlg_away_cr_le`, `noDistanceAway_cr_ge`, `noDistanceAway_optimal_cr`), Theorem 6 repaired (`contracting_crNoDistanceToward_ge`, `zigZagAlg_contracting_cr_ge`, counterexample `zigZagAlg_contracting_cr_gt_of_half_lt`), Theorems 7–8 (`noDistanceTowardAlg_cr_le`, `noDistanceToward_cr_ge`, `noDistanceTowardAlg_optimal`) |
| `NoSpeed.lean` | §4 (`sec:no_speed`) | Algorithm 5 (`noSpeedAwayAlg`), Lemma 9 (`noSpeedAwayAlg_cr_le_five`), Lemma 10 (`noSpeedAwayAlg_cr_le_of_speedGuess_ge`, `noSpeedAwayAlg_cr_le_of_gt_half`), Theorem 11 (`noSpeedAwayAlg_pow_two_cr_le`), Remark 2 (`noSpeedAway_cr_ge`), Algorithm 6 (`noSpeedTowardAlg`), Theorem 12 (`noSpeedTowardAlg_cr_le`, `noSpeedToward_cr_ge`, `noSpeedToward_optimal_cr`) |
| `NoKnowledge.lean` | §5 (`sec:no_knowledge`) | Algorithm 7 (`noKnowledgeAwayAlg`), Lemma 13 (`noKnowledgeAwayAlg_cr_le_of_catch`), Theorem 14 repaired (`noKnowledgeAwayAlg_pow_two_cr_le`, `noKnowledgeAwayAlg_pow_two_cr_le_of_le_two`, counterexample `noKnowledgeAwayAlg_literal_bound_false`), Remark 3 (`noKnowledgeAway_cr_ge`), Theorem 15 (`noKnowledgeToward_nonwaiting_strictly_worse`, `noKnowledgeToward_waiting_unique_optimal`, fixed-speed witness `noDistanceTowardAlg_cr_lt_waiting_of_lt_one_third`) |

## Formalization Notes

All results in `arXiv:2211.03686` are formalized in full, including self-contained proofs of both
the upper bound and the cone lower bound for Theorem 5 (`thm:no_dist_away_upper`, attributed to
Alpern and Gal). The following statement-level clarifications and repairs were verified during
formalization:

1. **Theorem 6 (`thm:contracting`, `main.tex:442-444`, `arXiv:2211.03686`) — inequality vs. equality**:
   The theorem statement writes that the competitive ratio of Algorithm 3 for any `0 ≤ a ≤ 1` *is*
   `1 + 1 / v`, whereas the surrounding prose (`main.tex:440, 457`) and proof (`main.tex:445-455`)
   establish the *lower bound* `≥ 1 + 1 / v` for any contracting algorithm. For any `0 < a ≤ 1` and
   `v > 1 / 2`, Algorithm 3 travels to `+1` on round `0` and attains ratio strictly larger than
   `1 + 1 / v` on the left-side unit-distance target (specifically `3` for `1 / 2 < v < 2` and
   `(v + 1) / (v - 1)` for `v ≥ 2`). We prove both the counterexample to literal equality
   (`Papers.arxiv_2211_03686.zigZagAlg_contracting_cr_gt_of_half_lt`) and the sharp lower bound
   for every contracting trajectory (`Papers.arxiv_2211_03686.contracting_crNoDistanceToward_ge`)
   and Algorithm 3 with `0 ≤ a ≤ 1` (`Papers.arxiv_2211_03686.zigZagAlg_contracting_cr_ge`).

2. **Theorem 14 (`thm:no_knowledge_away_upper_alt`, `main.tex:973-980`, `arXiv:2211.03686`) — small-parameter base case**:
   The proof (`main.tex:982-993`) analyzes termination in round `i + 1` with `i ≥ 1` so that the
   prior same-parity round `i - 1` exists. When `M := max(d, 1 / (1 - v))` is small (for example
   `d = 1`, `v = 1 / 16`, where `M = 16 / 15 < 2^(1/8)`), `log_2 (log_2 M) + 3 < 0`, making the
   literal expression `noKnowledgeAwayFormula d v` strictly smaller than `1`, whereas every
   trajectory has competitive ratio at least `1`. We prove this counterexample
   (`Papers.arxiv_2211_03686.noKnowledgeAwayAlg_literal_bound_false`) together with the sharp
   piecewise bound (`Papers.arxiv_2211_03686.noKnowledgeAwayAlg_pow_two_cr_le`): Algorithm 7 with
   `f_i = g_i = 2^i` achieves ratio at most `1 + 8 / d ≤ 9` whenever `max(d, 1 / (1 - v)) ≤ 2`,
   and at most the exact formula of Theorem 14 whenever `max(d, 1 / (1 - v)) ≥ 2`.
   In Algorithms 5 and 7 (`main.tex:628, 852`), the elapsed-time accumulator corresponds to the
   round-trip time `2 * |x_i|` used in Equations (659), (663), (873), and (878), and Lemma 13
   holds for any strictly increasing sequence `g` with `g 0 ≥ 0` (covering both `g 0 = 0` and
   `g_i = 2^i` with `g 0 = 1`).

3. **Theorem 15 (`thm:no_knowledge_toward`, `main.tex:1005-1021`, `arXiv:2211.03686`) — quantification over unknown speed**:
   Because the robot does not know `v > 0` in `NoKnowledge/Toward`, optimality is quantified across
   all speeds: `waitingTrajectory` achieves `1 + 1 / v` for every `v > 0`, and any trajectory that
   leaves the origin at some `t ≥ 0` incurs ratio strictly greater than `1 + 1 / v` on an
   adversarially chosen `(s, d, v)` with `d ≥ 1` and `v > 0`
   (`Papers.arxiv_2211_03686.noKnowledgeToward_nonwaiting_strictly_worse`), making waiting the
   unique trajectory achieving `∀ v > 0, crNoDistanceToward X v ≤ 1 + 1 / v`
   (`Papers.arxiv_2211_03686.noKnowledgeToward_waiting_unique_optimal`). For any single fixed
   `v ∈ (0, 1 / 3)`, `noDistanceTowardAlg v` beats `1 + 1 / v` at that `v`
   (`Papers.arxiv_2211_03686.noDistanceTowardAlg_cr_lt_waiting_of_lt_one_third`), illustrating
   why universal quantification over `v` is essential.
