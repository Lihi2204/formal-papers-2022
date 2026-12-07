# Synthesizing Attack-Aware Control and Active Sensing Strategies under Reactive Sensor Attacks

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, theorems, algorithm, correctness proofs, and
worked example from `arXiv:2204.01584v2`. All results live in `namespace Papers.arxiv_2204_01584`
and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record two mathematical discrepancies encountered in the compiled LaTeX source of
Sumukha Udupa, Abhishek N. Kulkarni, Shuo Han, Nandi O. Leslie, Charles A. Kamhoua, and Jie Fu,
*"Synthesizing Attack-Aware Control and Active Sensing Strategies under Reactive Sensor Attacks"*
(`arXiv:2204.01584v2`, `main_lcss_2022_revision.tex`), together with the
compiling Lean 4 counterexamples in `Papers/arxiv-2204.01584/Errata.lean` and the repaired
formulations proved in `Papers/arxiv-2204.01584/Defs.lean`,
`Papers/arxiv-2204.01584/Algorithm.lean`, and `Papers/arxiv-2204.01584/AlgCorrectness.lean`.

---

### 1. Belief Equivalence Class `[q]_~` and Per-State vs. Belief-Closed `Win_1^{=1}` in Lemma 2

- **Source location**: `arXiv:2204.01584v2`, `main_lcss_2022_revision.tex`, Section III,
  Definition 2, Definition 3, definitions of `[q]_~`, `Allow([q]_~, Y)`, and `Prog_1(R, Y)`,
  and Lemma 2.
- **Note**:
  1. **Unrestricted belief class `[q]_~`**: Definition 2 defines
     `Q_1 = {(s, B) | s ∈ S, B ⊆ S}` without restricting `s ∈ B`, and Section III
     defines `[q]_~ = [(s, B)]_~ = {(s', B) | B' = B}` as the set of states in `Q_1` with belief
     `B`, setting `Allow([q]_~, Y) = ⋂_{q' ∈ [q]_~} Allow(q', Y)`. Although Lemma 1 shows that
     every state `(s, B)` *reachable* from `q_0` satisfies `s ∈ B`, intersecting `Allow(q', Y)`
     over all `s' ∈ S` includes unreachable inconsistent pairs `(s', B)` with `s' ∉ B`. Whenever
     `G` contains an unreachable losing sink `z ∈ S \ F`, `(z, B)` has no transition into `Y_0`,
     forcing `Allow([q]_~, Y_0) = ∅` for *every* belief `B` (including in the paper's own Section IV
     example, where `s_5` is a losing sink).
  2. **Per-state vs. belief-closed `Win_1^{=1}` in Lemma 2**: Definition 3 introduces
     `Win_1^{=1}` after defining when a belief-based strategy is almost-sure winning from a given
     initial state, and Lemma 2 states that the fixed point `Y_N` of Algorithm 1 equals
     the set of almost-sure winning states `Win_1^{=1}`. In its proof, the inclusion
     `Win_1^{=1} ⊆ Y_{i+1}` argues that from any state in `Win_1^{=1}`, P1 has a belief-based
     strategy staying within `Win_1^{=1}`. Under a pointwise reading `{q | ∃ π_1, π_1 is ASW from q}`,
     a state `(s_1, {s_1, s_2})` can be individually almost-sure winning under a belief-based
     strategy tailored to `s_1` while `(s_2, {s_1, s_2})` is losing under that same strategy, so
     Algorithm 1 excludes `(s_1, {s_1, s_2})` via `Allow([q]_~, Y)`.
- **Lean counterexamples** (`Papers/arxiv-2204.01584/Errata.lean`):
  Both counterexamples are genuine `StochasticSensorGame` instances satisfying all standing
  assumptions of Definition 1 (`IsSensorInduced`, `IsEquivClassObs`, `IsAbsorbingGoal`, and
  `s_0 ∈ o_0`):
  - `Papers.arxiv_2204_01584.unrestrictedCounterexGame` (3 states, perfect sensors, no attacks,
    known initial state `o_0 = {s_0}`): `s_0` reaches goal `s_1` in one step and `s_2` is an
    unreachable losing sink; `unrestrictedCounterexGame_initial_mem_algOutput` and
    `unrestrictedCounterexGame_initial_isAugASW` show `q_0` is winning under `beliefClass`, whereas
    `unrestrictedCounterexGame_unrestrictedAllowBelief_empty` proves
    `unrestrictedAllowBelief initSafeSet {0} = ∅`.
  - `Papers.arxiv_2204_01584.perStateCounterexGame` (4 states, coarse sensor `{s_1, s_2}`,
    initial observation `o_0 = {s_1, s_2}`): `perStateCounterexGame_q0_isAugASW` proves that
    `(s_1, {s_1, s_2})` is individually almost-sure winning under a belief-based strategy, while
    `perStateCounterexGame_q0_notMem_algOutput` proves `(s_1, {s_1, s_2}) ∉ algOutput`.
- **Amended statements**:
  - `StochasticSensorGame.beliefClass` (`Papers/arxiv-2204.01584/Algorithm.lean`) restricts
    `[(s, B)]_~` to consistent pairs `{(s', B) | s' ∈ B}`, and `StochasticSensorGame.prog1`
    restricts `Q_1` membership to `s ∈ B`.
  - `StochasticSensorGame.algOutput_eq_beliefASWRegion`
    (`Papers/arxiv-2204.01584/AlgCorrectness.lean`) proves `algOutput = beliefASWRegion`, where
    `beliefASWRegion` (`IsUniformBeliefASW` in `Defs.lean`) consists of states lying in a
    belief-closed, belief-consistent, forward-invariant region on which a single belief-based
    strategy is uniformly almost-sure winning. Moreover, when the initial state is known
    (`o_0 = {s_0}`), as in Section IV,
    `StochasticSensorGame.mem_algOutput_iff_exists_beliefASW_of_known_init` proves the exact
    pointwise equivalence `q_0 ∈ algOutput ↔ ∃ π_1 : BeliefStrategy, IsAugASW q_0 (toAugP1Strategy π_1)`.

---

### 2. Case 3 Transition Mass Normalization in Definition 2

- **Source location**: `arXiv:2204.01584v2`, `main_lcss_2022_revision.tex`, Section III,
  Definition 2, Case 3 of Nature's transition function `δ`.
- **Note**:
  When `Post_G(s, a) ∩ F ≠ ∅` and `Post_G(s, a) \ F ≠ ∅`, Definition 2 Case 3 writes
  `δ((s, B', a, σ), q_F) = ε` and `δ((s, B', a, σ), (s', B', σ)) = 1 - ε` for `ε ∈ (0, 1)`.
  When `k = |Post_G(s, a) \ F| ≥ 2` non-goal successors exist, assigning `1 - ε` to each non-goal
  successor produces total outgoing weight `ε + k(1 - ε) = 1 + (k - 1)(1 - ε) > 1`, which does not
  sum to `1` and therefore does not define a probability distribution in `𝒟(Q ∪ {q_F})`.
- **Lean counterexample** (`Papers/arxiv-2204.01584/Errata.lean`):
  - `Papers.arxiv_2204_01584.one_lt_paperCase3TotalMass` proves `1 < ε + k * (1 - ε)` for all
    `k ≥ 2` and `0 < ε < 1`.
  - `Papers.arxiv_2204_01584.case3MassCounterexGame` (3-state game satisfying `IsSensorInduced`,
    `IsEquivClassObs`, `IsAbsorbingGoal`, and `s_0 ∈ o_0`, where `s_0` transitions uniformly to
    `{s_0, s_1, s_2}` with `F = {s_2}`, so `|Post_G(s_0, a_0) \ F| = 2`) witnesses
    `case3MassCounterexGame_one_lt_totalMass`.
- **Amended statements**:
  - `StochasticSensorGame.naturePMF` (`Papers/arxiv-2204.01584/Defs.lean`) collapses all goal mass
    `∑_{s' ∈ F} P(s, a, s')` onto `q_F` while preserving exact transition probabilities `P(s, a, s')`
    on `s' ∉ F`, and `StochasticSensorGame.naturePMFWithEps` scales non-goal transitions by
    `(1 - ε) * P(s, a, s') / ∑_{u ∉ F} P(s, a, u)` in Case 3 so total mass equals `1`
    (`case3MassCounterexGame_repaired_naturePMF_sum_eq_one`).
  - `StochasticSensorGame.isAugASWWith_naturePMFWithEps_iff` and
    `StochasticSensorGame.asw_belief_strategy_eps_imp_asw_in_game`
    (`Papers/arxiv-2204.01584/BeliefReduction.lean`) prove that qualitative almost-sure winning and
    Theorem 1 are invariant across both normalized kernels for every `ε ∈ (0, 1)`.

## Source & Attribution

- **Title**: *Synthesizing Attack-Aware Control and Active Sensing Strategies under Reactive Sensor Attacks*
- **Author(s)**: Sumukha Udupa, Abhishek N. Kulkarni, Shuo Han, Nandi O. Leslie, Charles A. Kamhoua, Jie Fu
- **Copyright**: Copyright © 2022 Sumukha Udupa, Abhishek N. Kulkarni, Shuo Han, Nandi O. Leslie, Charles A. Kamhoua, Jie Fu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.01584 (`arXiv:2204.01584v2`); DOI: https://doi.org/10.1109/LCSYS.2022.3187313; LCSS vol.7(2022)265-270
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Notes

This formalization covers all compiled mathematical content of `arXiv:2204.01584v2`
(`main_lcss_2022_revision.tex` and
`figures/example_base_graph.tex`): Definition 1, Problem 1,
Definition 2, Lemma 1, Definition 3, Theorem 1, Section III Step 1, Algorithm 1, Lemma 2,
Theorem 2, the augmented state-space complexity bound, and the Section IV 8-state example
(Figure 1 and Table 1 across Cases 1–3).

Play measures on infinite trajectories are constructed directly via Mathlib's Ionescu–Tulcea
trajectory kernel (`ProbabilityTheory.Kernel.traj` / `trajMeasure`) and TauCeti's
`ProbabilityTheory.Kernel.ofPMF` over `PMF` transition kernels.

Two compiled-source discrepancies were encountered and resolved with sharp amended formulations
and compiling counterexamples documented in `## Formalization Notes` and formalized in
[`Errata.lean`](Papers/arxiv_2204_01584/Errata.lean):

1. Restricting the belief equivalence class `[q]_~` in Section III to consistent pairs
   `{(s', B) | s' ∈ B}` and characterizing `algOutput` as the belief-closed, belief-consistent,
   forward-invariant almost-sure winning region `beliefASWRegion` (which coincides pointwise with
   individual almost-sure winning at `q_0` whenever the initial state is known, `o_0 = {s_0}`).
2. Normalizing Nature's Case 3 transition weights in Definition 2 (preserving exact transition
   probabilities in `naturePMF`, and scaling non-goal mass by `(1 - ε)` proportionally in
   `naturePMFWithEps`), together with a proof that qualitative almost-sure winning is invariant
   across both normalized kernels for every `ε ∈ (0, 1)`.

## Module Structure

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv-2204.01584.lean`](Papers/arxiv_2204_01584/) | Top-level umbrella re-exporting all seven modules. |
| [`TrajHelpers.lean`](Papers/arxiv_2204_01584/TrajHelpers.lean) | Discrete Ionescu–Tulcea trajectory helpers: one-step tower expansion, continuity from above for avoidance events, invariance, geometric hitting decay, and stratified lower bounds. |
| [`Defs.lean`](Papers/arxiv_2204_01584/Defs.lean) | `StochasticSensorGame` (Def. 1), observation-based strategies & Problem 1 (`IsASW`, `HasObsBasedASW`), augmented game `AugState` / `naturePMF` / `naturePMFWithEps` / `augPlayMeasure` (Def. 2), belief-based strategies & winning regions (Def. 3). |
| [`BeliefReduction.lean`](Papers/arxiv_2204_01584/BeliefReduction.lean) | Reachable belief consistency (`reachable_mem_belief`, Lemma 1), support-invariance of qualitative almost-sure winning (`isAugASWWith_naturePMFWithEps_iff`), and the reduction from belief-based strategies to observation-based strategies (`asw_belief_strategy_imp_asw_in_game`, Theorem 1). |
| [`Algorithm.lean`](Papers/arxiv_2204_01584/Algorithm.lean) | Perfect-information almost-sure reachability fixed point (`perfOuterGfp_eq_perfP1ASW`, `compl_perfOuterGfp_eq_perfP2PosWin`), belief-allowed actions (`allowBelief`), progress operators (`prog1`, `prog2`, `progN`), Algorithm 1 (`innerLfp`, `algOutput`), and state-space cardinality (`card_augState_eq`). |
| [`AlgCorrectness.lean`](Papers/arxiv_2204_01584/AlgCorrectness.lean) | Optimal randomized belief-based strategy (`optimalStrategy`), Theorem 2 (`beliefStrategy_is_asw_of_support_eq_optimalAllowSet`, `optimalStrategy_is_asw`), Lemma 2 (`algOutput_eq_beliefASWRegion`), Problem 1 synthesis bridge (`hasObsBasedASW_of_initialAugState_mem_algOutput`), and known-initial-state completeness (`mem_algOutput_iff_exists_beliefASW_of_known_init`). |
| [`Example.lean`](Papers/arxiv_2204_01584/Example.lean) | Section IV 8-state example graph (`exampleGame`, Figure 1), exact Table 1 verification for Cases 1–3 (`exampleCase1_table1`, `exampleCase2_table1`, `exampleCase3_table1`), and Problem 1 consequences at `s_6`. |
| [`Errata.lean`](Papers/arxiv_2204_01584/Errata.lean) | Genuine-carrier counterexamples witnessing the two formalization notes in `## Formalization Notes`. |

## Paper-to-Lean Correspondence

| Paper Result (`arXiv:2204.01584v2`) | Primary Lean Declarations (`Papers.arxiv_2204_01584`) |
|:--- |:--- |
| Definition 1 | `StochasticSensorGame`, `postState`, `postBelief`, `IsSensorInduced`, `IsEquivClassObs`, `IsAbsorbingGoal` |
| Problem 1 | `P1Strategy`, `P2Strategy`, `IsObsBased`, `playMeasure`, `IsASW`, `HasObsBasedASW` |
| Definition 2 | `AugState`, `initialAugState`, `naturePMF`, `naturePMFWithEps`, `augPlayMeasureWith`, `augPlayMeasure` |
| Lemma 1 | `AugReachable`, `reachable_mem_belief`, `reachable_mem_belief_of_isSensorInduced`, `reachable_qN_goal_inter_nonempty` |
| Definition 3 | `BeliefStrategy`, `toAugP1Strategy`, `IsAugASW`, `IsUniformBeliefASW`, `beliefASWRegion`, `perfP1ASW`, `perfP2PosWin` |
| Theorem 1 | `isAugASWWith_naturePMFWithEps_iff`, `asw_belief_strategy_imp_asw_in_game`, `asw_belief_strategy_eps_imp_asw_in_game`, `hasObsBasedASW_of_initialAugState_mem_beliefASWRegion` |
| Section III Step 1 | `perfOuterGfp`, `perfOuterGfp_eq_perfP1ASW`, `compl_perfOuterGfp_eq_perfP2PosWin` |
| Algorithm 1 | `allowState`, `beliefClass`, `allowBelief`, `prog1`, `prog2`, `progN`, `innerLfp`, `initSafeSet`, `algOutput` |
| Complexity (`|Q|` bound) | `card_augState_eq` |
| Lemma 2 | `algOutput_eq_beliefASWRegion`, `mem_algOutput_iff_exists_beliefASW_of_known_init` |
| Theorem 2 & Problem 1 synthesis | `optimalAllowSet`, `optimalStrategy`, `beliefStrategy_is_asw_of_support_eq_optimalAllowSet`, `optimalStrategy_is_asw`, `hasObsBasedASW_of_initialAugState_mem_algOutput` |
| Section IV Example (Fig. 1, Table 1) | `exampleGame`, `exampleCase1`–`3`, `exampleCase1_table1`–`exampleCase3_table1`, `exampleCase1_s6_hasObsBasedASW`, `exampleCase2_s6_hasObsBasedASW`, `exampleCase3_s6_not_exists_beliefASW` |
