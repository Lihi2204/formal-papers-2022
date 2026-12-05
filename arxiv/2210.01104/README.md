# Local Computation of Maximal Independent Set (`arXiv:2210.01104`)

Complete Lean 4 (`v4.36.0`) formalization of Mohsen Ghaffari's paper *"Local Computation of Maximal Independent Set"* (`arXiv:2210.01104`), verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Local Computation of Maximal Independent Set*
- **Author(s)**: Mohsen Ghaffari
- **Copyright**: Copyright © 2022 Mohsen Ghaffari (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.01104 (`arXiv:2210.01104`); arXiv:2210.01104
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live inside `namespace Papers.arxiv_2210_01104` and are re-exported by [Papers/arxiv_2210_01104.lean](Papers/arxiv_2210_01104/). The formalization builds directly on Mathlib (`SimpleGraph`, `PMF`, `GaloisField`, `LinearEquiv`) and `CslibFrontier` (`SimpleGraph.card_edist_le_le`, `Cslib.Probability.PMF`, `Fintype.dens_filter_comp_equiv`, `Cslib.Probability.IsKWiseIndependentHash`, `Cslib.Probability.isKWiseIndependentHash_polynomialHash`).

| Module | Contents |
| :--- | :--- |
| [Defs.lean](Papers/arxiv_2210_01104/Defs.lean) | `T`-round near-MIS LOCAL algorithm (`LocalConfig`, `RandTape`, `localState`, `localIndepSet`, `uncoveredSet`, `effProb`, `degSum`), adjacency-list oracle (`AdjListOracle`), and operational adaptive LCA query trees (`LCAQueryTree`). |
| [ProbTools.lean](Papers/arxiv_2210_01104/ProbTools.lean) | Discrete `PMF` probability and expectation, Markov inequality, Harris/FKG correlation inequality on finite product PMFs, Chernoff bounds, supermartingale bounds, and Lemma 2.5. |
| [LocalBounds.lean](Papers/arxiv_2210_01104/LocalBounds.lean) | Unconditional independence of `I`, Claim 2.1, Claim 2.2, strict temporal causality, and sleeping decomposition (`PreSleeping` / `ownSleeping`). |
| [LCASimulation.lean](Papers/arxiv_2210_01104/LCASimulation.lean) | Operational adaptive query tree `nearMISLCA` (zero direct access to `G` or `ρ`) and Lemma 2.3 (`lemma_2_3_lca_simulation`). |
| [SleepMistakes.lean](Papers/arxiv_2210_01104/SleepMistakes.lean) | Claim 2.8 (`claim_2_8_sleeping_halving`), sleeping-mistake classification, supermartingale analysis, and Claim 2.4 (`claim_2_4_sleep_mistakes`). |
| [DegreeClaims.lean](Papers/arxiv_2210_01104/DegreeClaims.lean) | Claim 2.6 (`claim_2_6_wrong_down`), Claim 2.7 (`claim_2_7_heavy`), Claim 2.9 (`claim_2_9_wrong_up_part1`, `claim_2_9_wrong_up_part2`), and Claim 2.10 (`claim_2_10_total_wrong`). |
| [GoodRounds.lean](Papers/arxiv_2210_01104/GoodRounds.lean) | Claim 2.11 (`claim_2_11_good_round_type1`), Claim 2.12 (`claim_2_12_good_round_type2`), and counterexample `claim_2_11_counterexample_outside_nbrhd`. |
| [PotentialAccounting.lean](Papers/arxiv_2210_01104/PotentialAccounting.lean) | Two-threshold degree potential `degPot`, greedy disjoint interval cover, and deterministic good-round lower bound (`deterministic_many_good_rounds`). |
| [LocalAnalysis.lean](Papers/arxiv_2210_01104/LocalAnalysis.lean) | Four-way supermartingale union bound, Lemma 2.13 (`lemma_2_13_local_analysis`, `lemma_2_13_local_analysis_disjoint`), and counterexample `sleeping_mistake_four_exponent_counterexample`. |
| [Shattering.lean](Papers/arxiv_2210_01104/Shattering.lean) | Induced connected components `inducedComp`, 2-hop metric separation, distance-5 tree extraction and Euler-tour counting (`validTreeSets`), generic shattering transfer (`shattering_tail_of_disjoint_bound`), and Lemma 2.14 (`lemma_2_14_shattering`). |
| [CompleteLCA.lean](Papers/arxiv_2210_01104/CompleteLCA.lean) | Corollary 2.15 (`corollary_2_15_near_mis_lca`), lexicographic greedy MIS (`greedyMIS`, `completeMIS`, `maximal_isIndepSet_completeMIS`), operational BFS LCA (`bfsCompLCA`, `completeMISLCA`), and Theorem 2.16 (`theorem_2_16_complete_lca`). |
| [BoundedRandomness.lean](Papers/arxiv_2210_01104/BoundedRandomness.lean) | Explicit universal `poly(Δ)` bounds (`stdLocalConfig`, `mainPolyExp`), `D`-wise independence LCA invariance (`prob_eval_eq_of_isKWiseIndependentHash`), `GF(2^m)` polynomial hash (`polyHashTape`), Theorem 1.1 (`theorem_1_1_main`), and unconditional non-degenerate witness (`theorem_1_1_nonvacuous_cycle4`). |

## Formalized Results

Every compiled claim, lemma, corollary, and theorem in `main.tex` (`arXiv:2210.01104`) is formalized below:

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2210_01104.*`) | Module |
| :--- | :--- | :--- |
| Theorem 1.1 (`L205–206`) | `theorem_1_1_main` (with non-degenerate witness `theorem_1_1_nonvacuous_cycle4`) | [BoundedRandomness.lean](Papers/arxiv_2210_01104/BoundedRandomness.lean) |
| Claim 2.1 (`clm:NeighborsIfNOTASLEEP`, `L313–315`) | `claim_2_1_neighbors_if_not_asleep` | [LocalBounds.lean](Papers/arxiv_2210_01104/LocalBounds.lean) |
| Claim 2.2 (`clm:messagesRead`, `L320–322`) | `claim_2_2_messages_read` | [LocalBounds.lean](Papers/arxiv_2210_01104/LocalBounds.lean) |
| Lemma 2.3 (`lem:LCA`, `L353–355`) | `lemma_2_3_lca_simulation` | [LCASimulation.lean](Papers/arxiv_2210_01104/LCASimulation.lean) |
| Claim 2.4 (`clm:sleepMistakes`, `L437–438`) | `claim_2_4_sleep_mistakes` | [SleepMistakes.lean](Papers/arxiv_2210_01104/SleepMistakes.lean) |
| Lemma 2.5 (`lem:conditioning`, `L458–460`) | `lemma_2_5_conditioning` | [ProbTools.lean](Papers/arxiv_2210_01104/ProbTools.lean) |
| Claim 2.6 (`clm:wrongDown`, `L465–467`) | `claim_2_6_wrong_down`, `claim_2_6_wrong_down_cond` | [DegreeClaims.lean](Papers/arxiv_2210_01104/DegreeClaims.lean) |
| Claim 2.7 (`clm: heavy`, `L473–475`) | `claim_2_7_heavy` | [DegreeClaims.lean](Papers/arxiv_2210_01104/DegreeClaims.lean) |
| Claim 2.8 (`L480–482`) | `claim_2_8_sleeping_halving` | [SleepMistakes.lean](Papers/arxiv_2210_01104/SleepMistakes.lean) |
| Claim 2.9 (`clm:wrongUp`, `L488–496`) | `claim_2_9_wrong_up_part1`, `claim_2_9_wrong_up_part2` | [DegreeClaims.lean](Papers/arxiv_2210_01104/DegreeClaims.lean) |
| Claim 2.10 (`clm:totalWrong`, `L511–512`) | `claim_2_10_total_wrong` | [DegreeClaims.lean](Papers/arxiv_2210_01104/DegreeClaims.lean) |
| Claim 2.11 (`clm:good1`, `L517–519`) | `claim_2_11_good_round_type1` | [GoodRounds.lean](Papers/arxiv_2210_01104/GoodRounds.lean) |
| Claim 2.12 (`clm:good2`, `L524–526`) | `claim_2_12_good_round_type2`, `claim_2_12_good_round_type2_uncond` | [GoodRounds.lean](Papers/arxiv_2210_01104/GoodRounds.lean) |
| Lemma 2.13 (`lem:localAnalysis`, `L531–533`) | `lemma_2_13_local_analysis`, `lemma_2_13_local_analysis_pow_ten`, `lemma_2_13_local_analysis_disjoint` | [LocalAnalysis.lean](Papers/arxiv_2210_01104/LocalAnalysis.lean) |
| Lemma 2.14 (`lem:shattering`, `L545–547`) | `lemma_2_14_shattering`, `lemma_2_14_tail` | [Shattering.lean](Papers/arxiv_2210_01104/Shattering.lean) |
| Corollary 2.15 (`crl:LCA`, `L555–557`) | `corollary_2_15_near_mis_lca` | [CompleteLCA.lean](Papers/arxiv_2210_01104/CompleteLCA.lean) |
| Theorem 2.16 (`L563–565`) | `theorem_2_16_complete_lca` | [CompleteLCA.lean](Papers/arxiv_2210_01104/CompleteLCA.lean) |

## Formalization Notes

During formalization of `arXiv:2210.01104`, two minor statement-level discrepancies in intermediate claims were identified and resolved cleanly without affecting any main theorem (Lemmas 2.13–2.14, Corollary 2.15, Theorem 2.16, and Theorem 1.1 all hold unconditionally as stated):

1. **Sleeping-mistake threshold exponent (`main.tex:418` vs. `main.tex:444`)**:
   In the definition of a sleeping mistake period at `main.tex:418`, a sleeping declaration for `[t, t + (t - t')]` triggered by `|N_t(v)| > 2^{5(t-t')} + K` is classified as a mistake whenever `∑_{u ∈ Γ(v)} p_{t'}(u) ≤ 2^{4(t-t')}`. However, the proof of Claim 2.4 (`main.tex:444`) uses the threshold `2^{3(t-t')}` so that `𝔼[|N_t(v)|] ≤ 2^{t-t'} ∑_{u ∈ Γ(v)} p_{t'}(u) ≤ 2^{4(t-t')}` remains strictly below the trigger threshold `2^{5(t-t')} + K`. Under the literal `2^{4(t-t')}` threshold at `main.tex:418`, `𝔼[|N_t(v)|]` can equal `2^{5(t-t')}` and the trigger event occurs with constant probability exceeding `δ⁵`. This is formally witnessed by `Papers.arxiv_2210_01104.sleeping_mistake_four_exponent_counterexample` ([LocalAnalysis.lean](Papers/arxiv_2210_01104/LocalAnalysis.lean)), which constructs `N = 2^21` independent neighbors with `j = 4`, `e = 5`, `p_{t'}(u) = 2⁻⁵` (so `N · 2⁻⁵ = 2^{16} = 2^{4 · 4}` and `|N_t(v)| ~ Bin(2^{21}, 1/2)` with mean `2^{20} = 2^{5 · 4}`), where `Pr[|N_t(v)| > 2^{5 · 4} + 220] ≥ 1/24 > δ⁵`. Following `main.tex:444`, the formalization adopts the threshold `2^{3(t-t')}`, under which Claim 2.4 (`claim_2_4_sleep_mistakes`) and all downstream potential-accounting and shattering lemmas hold unconditionally.

2. **Open vs. closed neighborhood in Claim 2.11 (`clm:good1`, `main.tex:518`)**:
   Claim 2.11 (`main.tex:518`) states that in an intact type-1 good round, node `v` joins `I` with probability at least `δ²/3` independently of the randomness of `V \ Γ(v)`. Because `Γ(v)` denotes the open neighborhood (`main.tex:232`, `v ∉ Γ(v)`), fixing the randomness of `V \ Γ(v)` fixes `v`'s own marking randomness `ρ_t(v)`, allowing `ρ_t(v) > 1/2` so that `v` never marks and joins with probability `0`. This is formally witnessed by `Papers.arxiv_2210_01104.claim_2_11_counterexample_outside_nbrhd` ([GoodRounds.lean](Papers/arxiv_2210_01104/GoodRounds.lean)) on `K_2` (`Fin 2`, `cfg = ⟨1, 220, 1⟩`) with `ρ_1(0) = 2^B - 1`, where round `1` satisfies the type-1 good-round conditions yet `Pr[v joins in round 1 | ρ_{V \ Γ(v)}] = 0`. In `claim_2_11_good_round_type1` ([GoodRounds.lean](Papers/arxiv_2210_01104/GoodRounds.lean)), we prove the exact `≥ δ²/3` bound independently of the randomness outside the closed 1-hop ball `Γ¹(v) = Γ(v) ∪ {v}` (for any `S ⊇ ball1 G v`, hence in particular for `S = ball2 G v` used in Lemma 2.13 and Lemma 2.14).

3. **Minor notation and boundary clarifications (`main.tex:296, 304, 320, 399, 416`)**:
   - In Step 3 (`main.tex:304`), `ρ_t(u) ≤ p_t(v)` is read as `ρ_t(v) ≤ p_t(v)` (consistent with Step 4 and `main.tex:252`); in `main.tex:416, 424–426, 430`, `∑_{u ∈ Γ(v)} p_t(v)` is read as `∑_{u ∈ Γ(v)} p_t(u)` (consistent with `main.tex:418`).
   - In Step 2 (`main.tex:296`), the refinement range `step2Range` in `Defs.lean` follows `[t - 2(t'' - t), t - (t'' - t) - 1]` literally and is therefore empty when `t'' = t` (it does not include `r = t - 1`). Consequently, for Step 4 (`main.tex:306, 399`), `card_relNbrs_self_le` in `LocalBounds.lean` proves the deterministic bound `|N_t(v)| ≤ 2^{15} + K` (rather than `2^{10} + K`), which is used in `lemma_2_3_lca_simulation`. For `t'' ≥ t + 1`, `claim_2_1_neighbors_if_not_asleep` proves `|N_{t''}(v)| ≤ 2^{10(t'' - t + 1)} + K`, and `claim_2_2_messages_read` proves the bound `2^{25(t - t' + 1)} + K(t - t')` across both Step 1 and Step 2 messages.
   - In `BoundedRandomness.lean`, the `poly(Δ, log n)` bounded-randomness transformation (`main.tex:205, 574`) is formalized explicitly via `D`-wise independent polynomial hashing over `GaloisField 2 m` (`Cslib.Probability.isKWiseIndependentHash_polynomialHash`), yielding an explicit universal constant exponent `mainPolyExp` independent of `G`, `Δ`, `n`, `c`, and `ε`.

4. **Algorithmic refinements in `Defs.lean` (`initSleeping` and `markedInRound`)**:
   - **`initSleeping` interval extension**: In `Defs.lean`, `initSleeping` extends the initialization sleeping interval from `[t, t + z]` to `[t, max (2*t - 1) (t + z)]` so that Claim 2.2 Part (A) (`claim_2_2_messages_read`) holds unconditionally when `N_{t'}(v)` is not refined after initialization.
   - **Start-of-round `dead` flag in `markedInRound`**: In `Defs.lean`, `markedInRound` checks the start-of-round `dead` status (from before Step 1 of round `t`) rather than updating `dead` mid-round before marking, so that round-`t` marking decisions depend only on the pre-round state and the round-`t` randomness `ρ_t`, preserving conditional independence across vertices in round `t`.
