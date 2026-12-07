# Deterministic Non-Adaptive Contention Resolution on a Shared Channel (`arXiv:2209.13423v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

- **Authors**: Gianluca De Marco, Dariusz R. Kowalski, Grzegorz Stachowiak
- **Title**: *Deterministic non-adaptive contention resolution on a shared channel*
- **Preprint**: `arXiv:2209.13423v2` (https://arxiv.org/abs/2209.13423)

## Overview & Verification Scope

This formalization covers every compiled definition, algorithm, fact, lemma, and theorem of `DetCR.tex` (`arXiv:2209.13423v2`) inside `namespace Papers.arxiv_2209_13423`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Four minor compiled-source discrepancies discovered during formalization (a constant comparison in the proof of Lemma 3.4, pseudocode phase-offset indexing in Algorithms 2 and 3, an uncapped probability formula in Definition 4.2 for phases `4 ≤ i ≤ 8`, and the `4√2` thinning threshold in Lemmas 4.6–4.7) are documented with formalized counterexamples and adjusted formulations in `## Formalization Notes`. All four main theorems (Theorems 1.1–1.4) and their channel utilization corollaries are proved in full.

## Module Map

| Module | Paper Section & Results |
| --- | --- |
| `Papers/arxiv_2209_13423/Defs.lean` | Section 1.1 (`The Model`): `Schedule`, `WakeUpPattern`, `no-ack` and `ack` operational semantics (`IsContentionResolutionNoAck`, `IsContentionResolutionAck`), `scheduledTransmissionCount`, `channelUtilization`, and `exists_nontrivial_ack_separation_witness`. |
| `Papers/arxiv_2209_13423/CanonicalWakeUp.lean` | Single-round success probability bounds (`(1/4)^σ`), meaningful rounds, block partition, silent-round compression (`compressWakeUpAt`), and canonical wake-up pattern counting (`canonicalWakeUpPatterns`). |
| `Papers/arxiv_2209_13423/ProductSchedule.lean` | Finite product-Bernoulli schedule distributions (`prodProb`, `condProdProb`), conditional slice expectations (`avgCoords`), filtrations (`DependsBefore`, `DependsLe`), and adapted supermartingale concentration bounds. |
| `Papers/arxiv_2209_13423/KnownSchedule.lean` | Section 2 (`SloFI`): Algorithm 1 (`slofiSchedule`), Fact 2.1 (`slofi_exists_block_partition`), Definition 2.1 (`slofiPhaseProb`, `slofiProb`), Lemma 2.1 (`slofi_station_round_success_prob_gt`), Lemma 2.2 (`slofiSigma_le_two_of_slofiGoodSegment`), and filtration slice identities. |
| `Papers/arxiv_2209_13423/KnownContention.lean` | Section 2 (`SloFI`): Lemma 2.3 (`slofi_not_goodSegment_condProb_le`), Lemma 2.4 (`slofi_block_failure_prob_lt`), Theorem 2.1 (`slofi_random_latency_prob_gt`), Theorem 1.1 (`exists_slofi_schedule_known_contention_ack`), and channel utilization corollary (`exists_slofi_schedule_channelUtilization_ge`). |
| `Papers/arxiv_2209_13423/LowerBoundPrelims.lean` | Section 3: Lemma 3.1 (`scheduledTransmissionCount_ge_of_isContentionResolutionAck`), Lemma 3.2 (`probAtMostOne_le_mul_exp`, `prodProb_card_filter_le_one_le_mul_exp`), Lemma 3.3 (`sum_uniformWakeup_prob_ge_of_isContentionResolutionAck`), and initial pair-jamming (`exists_initial_pair_jamming`). |
| `Papers/arxiv_2209_13423/MultiScalePartition.lean` | Section 3: multi-scale partition budget (`sum_scalePartReal_le_half`, `exists_disjoint_scale_partition`), telescoping load bound (`telescoping_eta_sum`, `sum_uniformWakeupTxProb_ge_two_add_eta_mul_log`), and same-`ε` constant discrepancy witness and repair (`same_eps_sigma_bound_lt_target`, `reparam_sigma_sq_bound_ge_target`). |
| `Papers/arxiv_2209_13423/LowerBound.lean` | Section 3: uniform product jamming (`exists_uniform_wakeup_jamming`), Lemma 3.4 (`exists_wakeUpPattern_no_success_up_to`), Theorem 1.2 (`no_schedule_resolves_ack_within_one_div_four_add_delta`, `no_algorithm_family_latency_lt_quarter_sq_div_log`, `no_algorithm_family_latency_eventually_le_one_div_four_add_delta`), and channel utilization upper bound (`not_channelUtilization_ge_four_add_delta_log_div_k`). |
| `Papers/arxiv_2209_13423/UnknownNoAck.lean` | Subsection 4.1 (`SPoRD`): Algorithm 2 (`spordSchedule`), Definition 4.1 (`spordPhaseProb`, `spordProb`), Lemmas 4.1–4.4 (`spord_single_round_success_prob_gt`, `spordCumProb_lt_two_sqrt`, `card_spord_rounds_sigma_lt_one_ge`, `spord_station_success_prob_ge`), Theorem 1.3 (`exists_spord_schedule_unknown_contention_noAck`), and channel utilization corollary (`exists_spord_schedule_channelUtilization_ge`). |
| `Papers/arxiv_2209_13423/UnknownAckSchedule.lean` | Subsection 4.2 (`SPoRDAck`): Algorithm 3 (`spordAckSchedule`), Definition 4.2 (`spordAckPhaseProb`, `spordAckProb`), Lemma 4.5 (`spordAckCumProb_lt_two_sqrt_mul_log`), Lemma 4.6 (`card_spordAck_rounds_sigma_le_quarter_ge`, `card_spordAck_rounds_sigma_le_four_sqrt_two_ge`), filtration slice identities, and counterexamples (`spordAck_uncapped_counterexample`, `spord_one_indexed_offset_skip_witness`, `spordAck_four_sqrt_two_thinning_counterexample`). |
| `Papers/arxiv_2209_13423/UnknownAck.lean` | Subsection 4.2 (`SPoRDAck`): Lemma 4.7 (`spordAck_quarter_rounds_sigma_le_one_prob_ge`), Lemma 4.8 (`spordAck_station_success_prob_ge`), Theorem 1.4 (`exists_spordAck_schedule_unknown_contention_ack`), and channel utilization corollary (`exists_spordAck_schedule_channelUtilization_ge`). |
| `Papers/arxiv_2209_13423.lean` | Top-level umbrella re-exporting all 11 modules. |

## Main Results

- **Theorem 1.1** (`Papers.arxiv_2209_13423.exists_slofi_schedule_known_contention_ack`): Known contention `k` with acknowledgments admits a deterministic `SloFI` schedule resolving contention in `O(k log k log N)` rounds, with channel utilization `Ω(1 / (log k log N))` (`exists_slofi_schedule_channelUtilization_ge`).
- **Theorem 1.2** (`Papers.arxiv_2209_13423.no_schedule_resolves_ack_within_one_div_four_add_delta`, `no_algorithm_family_latency_lt_quarter_sq_div_log`): For unknown contention `k`, even with acknowledgments, no deterministic non-adaptive algorithm achieves latency `⌊c k^2 / log k⌋₊` for any constant `c < 1/4` (equivalently `c = 1 / (4 + δ)` for any `δ > 0`), yielding an `O(log k / k)` upper bound on channel utilization (`not_channelUtilization_ge_four_add_delta_log_div_k`).
- **Theorem 1.3** (`Papers.arxiv_2209_13423.exists_spord_schedule_unknown_contention_noAck`): Unknown contention `k` without acknowledgments admits a single deterministic `SPoRD` schedule (independent of `k`) resolving contention in `O(k^2 log N)` rounds for all `1 ≤ k ≤ N`, with channel utilization `Ω(1 / (k log N))` (`exists_spord_schedule_channelUtilization_ge`).
- **Theorem 1.4** (`Papers.arxiv_2209_13423.exists_spordAck_schedule_unknown_contention_ack`): Unknown contention `k` with acknowledgments admits, for any `d : ℝ`, a constant `c > 0` and a single deterministic `SPoRDAck` schedule (independent of `k`) resolving contention in `O(k^2 log N / log k)` rounds simultaneously for all `2 ≤ k ≤ N` satisfying `log (log N) ≤ d * log k`, with channel utilization `Ω(log k / (k log N))` (`exists_spordAck_schedule_channelUtilization_ge`).

## Formalization Notes

This file records minor compiled-source discrepancies in `DetCR.tex` (`arXiv:2209.13423v2`, Gianluca De Marco, Dariusz R. Kowalski, and Grzegorz Stachowiak, *"Deterministic non-adaptive contention resolution on a shared channel"*) that are false under the paper's standing assumptions, together with formalized counterexamples (proved under standard Lean axioms) and adjusted formulations preserving all four main theorems (Theorems 1.1–1.4).

### 1. Constant comparison in the proof of Lemma 3.4 (`DetCR.tex:1862`, `arXiv:2209.13423v2`)

- **Compiled statement**: At the conclusion of the proof of Lemma 3.4 (`\label{lem:lb-final}`, `DetCR.tex:1862`), with `k' = k (1 - 2 ε)` (`DetCR.tex:1750`) and the telescoping bound `σ(t) ≥ (k' log k / (2 c k)) (1 - ε)` (`DetCR.tex:1839`), the paper asserts that `(k' log k / (2 c k)) (1 - ε) ≥ (2 + ε) log k` holds for `c ≤ (1 - 2 ε) / (4 + 2 ε)`.
- **Counterexample**: Substituting `k' = k (1 - 2 ε)` and `c = (1 - 2 ε) / (4 + 2 ε)` yields `(2 + ε) (1 - ε) log k`, which is strictly smaller than `(2 + ε) log k` for every `0 < ε < 1/2` and `k ≥ 2`, because of the extra `(1 - ε)` factor from the geometric telescoping sum. Proved in `Papers.arxiv_2209_13423.same_eps_sigma_bound_lt_target` (`MultiScalePartition.lean`).
- **Formalization**: Decoupling the internal partition step parameter `η = ε / 6` (using `2 ⌈k η⌉₊` initial pair-jamming stations and effective remaining pool `k_eff = k (1 - ε / 2)`) yields `(k_eff log k / (2 c k)) (1 - η)^2 ≥ (2 + η) log k` (`Papers.arxiv_2209_13423.reparam_sigma_bound_ge_target`, `Papers.arxiv_2209_13423.reparam_sigma_sq_bound_ge_target`), establishing Lemma 3.4 and Theorem 1.2 for the exact stated constant `c = (1 - 2 ε) / (4 + 2 ε)` (`Papers.arxiv_2209_13423.exists_wakeUpPattern_no_success_up_to`, `Papers.arxiv_2209_13423.no_schedule_resolves_ack_within_one_div_four_add_delta`).

### 2. Phase-offset indexing in Algorithms 2 and 3 (`DetCR.tex:1915, 1944, 2256`, `arXiv:2209.13423v2`)

- **Compiled statement**: While `DetCR.tex:1912` states that the `j`-th round (`1 ≤ j ≤ T`) of phase `i` (`i ≥ 1`) corresponds to local round `(i - 1) T + j`, the immediately following sentence (`DetCR.tex:1915`) and the pseudocode of Algorithm 2 (`\label{alg:non-adaptive}`, `DetCR.tex:1944`) and Algorithm 3 (`\label{alg:non-adaptive-ack}`, `DetCR.tex:2256`) write local round `i T + j` for `i ≥ 1`.
- **Counterexample**: Under literal `i T + j` indexing with `i ≥ 1`, local rounds `1, …, T` are never transmitted in, so no station can succeed within its first `T` rounds. Proved in `Papers.arxiv_2209_13423.spord_one_indexed_offset_skip_witness` (`UnknownAckSchedule.lean`).
- **Formalization**: Using the intended `(i - 1) T + j` indexing from `DetCR.tex:1912` (`Papers.arxiv_2209_13423.spordSchedule` in `UnknownNoAck.lean` and `Papers.arxiv_2209_13423.spordAckSchedule` in `UnknownAckSchedule.lean`) aligns local round `1` with phase `i = 1, j = 1` and yields Theorems 1.3 and 1.4.

### 3. Uncapped probability in Definition 4.2 (`DetCR.tex:2288`, `arXiv:2209.13423v2`)

- **Compiled statement**: Definition 4.2 (`\label{schedack}`, `DetCR.tex:2285–2288`) sets `Pr(S_{v,i,j} = 1) = 1/2` for `1 ≤ i ≤ 3` and `Pr(S_{v,i,j} = 1) = √(ln i / i)` for `i ≥ 4`.
- **Counterexample**: For `4 ≤ i ≤ 8`, `√(ln i / i) > 1/2` (for example, at `i = 4`, `√(ln 4 / 4) = √(ln 2 / 2) > 0.588 > 1/2`, whereas at `i = 9`, `√(ln 9 / 9) < 1/2`), which breaks monotonicity from phase 3 (`1/2`) and violates the `p ≤ 1/2` hypothesis needed for the single-round lower bound `p * 4^{-σ}` of Lemma 4.1 on a 20-station wake-up pattern. Proved in `Papers.arxiv_2209_13423.spordAck_uncapped_counterexample` (`UnknownAckSchedule.lean`).
- **Formalization**: Capping the phase probability at `min(1/2, √(ln i / i))` — the exact formula already used in the proof of Lemma 4.5 at `DetCR.tex:2325` (`Papers.arxiv_2209_13423.spordAckPhaseProb`) — restores `p ≤ 1/2` and antitonicity across all phases.

### 4. Thinning threshold `γ = 4√2` and expectation factor in Lemmas 4.6–4.7 (`DetCR.tex:2352, 2400, 2435, 2498`, `arXiv:2209.13423v2`)

- **Compiled statement**: Lemma 4.6 (`\label{sumack}`, `DetCR.tex:2352`) establishes `σ(r) ≤ 4√2 ln k` on at least half of the rounds `[1, L]_v`, and the proof of Lemma 4.7 (`\label{suback}`, `DetCR.tex:2400, 2435`) uses `γ = 4√2` together with a thinning probability `k^{-1/2} / q_r` (which requires `q_r ≥ k^{-1/2}`). Additionally, `DetCR.tex:2498` writes `μ = k^{-1/2} (c k^2 ln N / ln k)` for the expected number of 1s in a length-`L/4` binary sequence (omitting the factor `1/4`).
- **Counterexample**: Under `1 < σ(r) ≤ 4√2 ln k`, the total single-round success probability `q_r` can be strictly less than `k^{-1/2}`, making `k^{-1/2} / q_r > 1`. Specifically, on a genuine 16-station wake-up pattern at local round `9` (`c = 1, T = 1`), `1 < σ ≤ 4√2 ln 16` holds while `q_r < 16^{-1/2} = 1/4`. Proved in `Papers.arxiv_2209_13423.spordAck_four_sqrt_two_thinning_counterexample` (`UnknownAckSchedule.lean`).
- **Formalization**: Taking `c ≥ max(65536, 4096 (d + 10))` tightens the Markov threshold in Lemma 4.6 from `4√2 ln k` to `(1/4) ln k` (`Papers.arxiv_2209_13423.card_spordAck_rounds_sigma_le_quarter_ge`, alongside the literal `4√2 ln k` corollary `Papers.arxiv_2209_13423.card_spordAck_rounds_sigma_le_four_sqrt_two_ge`). Whenever `1 < σ ≤ (1/4) ln k`, `q_r ≥ (1/4)^{(1/4) ln k} = k^{-(\ln 2)/2} ≥ k^{-1/2}` (`Papers.arxiv_2209_13423.totalRoundSuccessProb_ge_rpow_neg_half`). Retaining the exact `L / 4` count in the adapted Chernoff bound yields Lemma 4.7 (`Papers.arxiv_2209_13423.spordAck_quarter_rounds_sigma_le_one_prob_ge`), Lemma 4.8 (`Papers.arxiv_2209_13423.spordAck_station_success_prob_ge`), and Theorem 1.4 (`Papers.arxiv_2209_13423.exists_spordAck_schedule_unknown_contention_ack`).

## Source & Attribution

- **Title**: *Deterministic non-adaptive contention resolution on a shared channel*
- **Author(s)**: Gianluca De Marco, Dariusz R. Kowalski, Grzegorz Stachowiak
- **Copyright**: Copyright © 2022 Gianluca De Marco, Dariusz R. Kowalski, Grzegorz Stachowiak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.13423 (`arXiv:2209.13423v2`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
